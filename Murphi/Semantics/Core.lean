import Murphi.Semantics.Domain
import Murphi.Semantics.Purity

/-!
# Denotational semantics of Murphi expressions, statements and procedures

Every syntactic category is mapped to a Lean function:

* type expressions `⟦T⟧ : Ctx → Except Err Ty`   (`TypeExpr.denote`)
* expressions      `⟦e⟧ : Ctx → ExprM Value`      (`Expr.denote`)
* statements       `⟦S⟧ : Ctx → StmtM Unit`       (`Statement.denote`)
* procedures and functions, as `ProcSem`          (`ProcDecl.denote`)

The brackets are available as notation (scoped in `Murphi`).

The monads describe what a construct may do with the store: expressions only
read it (`ExprM`), declarations and procedure bodies change it (`StoreM`), and
statements change it and may also end early with `return` (`StmtM`). Each lifts
into the next, so an expression can be used directly where a statement is
expected. Statements also record the messages of the covers they run with a
true condition, so that a transition is labelled with the covers it hits;
procedures pass on those of their bodies.

The definitions are structurally recursive on the syntax, so the denotation of
a construct is built from the denotations of its parts. The context `Ctx` is
itself semantic: it maps procedure names to their meanings (`ProcSem`) rather
than to their syntax, so a call does not need to recurse back into the syntax
of the callee. Recursive procedures are handled at the program level, by
building the procedure environment as a sequence of approximations
(see `procApprox`).

Choices made where Murphi's documentation is silent or where we model a fragment:

* Expressions do not change the store. Rumur allows functions with side
  effects, but they are outside the supported fragment: well-formed programs
  (`Program.WellFormed`) have none (`impureFunctions`, in `Purity.lean`).
* `&`, `|`, `->`, `?:` and the quantifiers `forall`/`exists` evaluate
  left to right and stop early, so `i <= N & a[i] = x` does not fail when `i`
  is out of bounds.
* Reading an undefined scalar (as an operand, condition, index, or the right
  side of an assignment) is a runtime error, as in rumur. Records and arrays
  with undefined parts can be copied; the parts stay undefined.
* `var` parameters are passed by reference (as aliases of the caller's
  location). Value parameters are read-only inside the callee.
* Rumur does not bound `while` loops (unlike CMurphi's `-loopmax`). To keep the
  semantics total, a loop running for more than `Config.loopFuel` iterations fails
  with `Err.outOfFuel`, like calls nested deeper than `Config.depth`.
* `put` statements have no effect, except that evaluating their argument can
  fail.
* Integers are bounded by the C type rumur uses for values (`Config.valueType`,
  rumur's `--value-type`). Every arithmetic result must fit it, intermediate
  ones included, or it is a runtime error. Range checks happen on assignment
  and parameter passing. `/` and `%` round toward zero, as in C. A literal that
  does not fit is a static error: rumur would silently wrap it. As in rumur, a
  negated number `-n` is the literal `-n`, so that e.g. `-128` fits `int8`.
-/

namespace Murphi

/-- Semantic interpretations of bound identifiers. -/
inductive Binding
  /-- A variable stored in a store slot. -/
  | var : Nat → Ty → Binding
  /-- A reference to (part of) another variable: aliases and `var` parameters. -/
  | alias : Loc → Ty → Binding
  /-- A read-only value: constants, enumeration constants, quantifier and loop
  variables, value parameters and aliases of non-designator expressions. -/
  | val : Value → Binding
  deriving Repr, Inhabited

/-- Evaluated actual parameters: a value, or a reference for a `var` parameter. -/
inductive Arg
  | val : Value → Arg
  | ref : Loc → Ty → Arg
  deriving Repr, Inhabited

/-- Abrupt completion of statements. -/
inductive Exit
  | err : Err → Exit
  | ret : Option Value → Exit
  deriving Inhabited

abbrev ExprM := ReaderT Store (Except Err)
abbrev StoreM := StateT Store (Except Err)
/-- `ExceptT` is outside `StateT`, so the store at a `return` is kept. The inner
state is the list of covers hit so far, in order. -/
abbrev StmtM := ExceptT Exit (StateT Store (StateM (List String)))

instance : MonadLift ExprM StoreM where
  monadLift m := do return ← m.run (← get)

instance : MonadLift StoreM StmtM where
  monadLift m := do
    match m.run (← getThe Store) with
    | .ok (a, s) => set s; pure a
    | .error e => throw (Exit.err e)

/-- Record that covers were hit. -/
def hit (ms : List String) : StmtM Unit := modifyThe (List String) (· ++ ms)

/-- The result, the final store and the covers hit. -/
def StmtM.exec (m : StmtM Unit) (s : Store) : Except Exit Unit × Store × List String :=
  let ((r, s), ms) := (m.run.run s).run []
  (r, s, ms)

/-- Denotations of procedures and functions. -/
structure ProcSem where
  /-- `true` for each `var` parameter. -/
  varParams : List Bool
  /-- Functions return a value, procedures `none`; with the covers hit. -/
  call : List Arg → StoreM (Option Value × List String)

instance : Inhabited ProcSem := ⟨⟨[], fun _ => throw .outOfFuel⟩⟩

/-- Rumur's C types for scalar values (`--value-type`). Rumur uses the `_fast`
variants, whose widths are those of LP64 Linux here: 8 bits for the 8-bit types,
64 bits for the others. `int64_t` and `uint64_t` are left out: rumur rejects
them, as it needs a spare value for undefined, and they would behave like the
32-bit types anyway. -/
inductive ValueType
  | uint8 | int8 | uint16 | int16 | uint32 | int32
  deriving Repr, DecidableEq, Inhabited

def ValueType.bounds : ValueType → Int × Int
  | .uint8 => (0, 2 ^ 8 - 1)
  | .int8 => (-2 ^ 7, 2 ^ 7 - 1)
  | .uint16 | .uint32 => (0, 2 ^ 64 - 1)
  | .int16 | .int32 => (-2 ^ 63, 2 ^ 63 - 1)

def ValueType.fits (vt : ValueType) (n : Int) : Bool :=
  vt.bounds.1 ≤ n && n ≤ vt.bounds.2

/-- Parameters of the semantics: rumur's value type, and bounds for the parts
that rumur leaves unbounded. Exceeding the bounds fails with `Err.outOfFuel`. -/
structure Config where
  /-- Maximal number of iterations of a `while` loop. -/
  loopFuel : Nat := 1000
  /-- Maximal depth of procedure and function calls. -/
  depth : Nat := 256
  /-- Rumur's `--value-type`. Its default, `auto`, is not mirrored yet. -/
  valueType : ValueType := .int32
  deriving Inhabited

/-- Static environment: the bindings, types and procedures in scope, and the
configuration, which is the same throughout a program. Lists are searched front
to back, so newer bindings shadow older ones. -/
structure Ctx where
  names : List (ID × Binding) := [("true", .val (.bool true)), ("false", .val (.bool false))]
  types : List (ID × Ty) := [("boolean", .bool)]
  procs : List (ID × ProcSem) := []
  cfg : Config := {}
  deriving Inhabited

mutual
def TypeExpr.enumConsts : TypeExpr → List ID
  | .enum cs => cs
  | .record ds => Decl.enumConstsList ds
  | .array i e => i.enumConsts ++ e.enumConsts
  | _ => []

def Decl.enumConstsList : List Decl → List ID
  | [] => []
  | .var _ te :: ds => te.enumConsts ++ Decl.enumConstsList ds
  | _ :: ds => Decl.enumConstsList ds
end

namespace Ctx

def bind (ctx : Ctx) (x : ID) (b : Binding) : Ctx := { ctx with names := (x, b) :: ctx.names }
def bindVal (ctx : Ctx) (x : ID) (v : Value) : Ctx := ctx.bind x (.val v)
def bindVals (ctx : Ctx) (bs : List (ID × Value)) : Ctx := bs.foldl (fun c (x, v) => c.bindVal x v) ctx

def bindType (ctx : Ctx) (x : ID) (t : Ty) : Ctx := { ctx with types := (x, t) :: ctx.types }

/-- Bind the enumeration constants declared by a type expression, once the type
is evaluated. -/
def bindEnumConsts (ctx : Ctx) (te : TypeExpr) : Ctx :=
  te.enumConsts.foldl (fun c x => c.bindVal x (.enum x)) ctx

def lookup (ctx : Ctx) (x : ID) : Except Err Binding :=
  match ctx.names.lookup x with
  | some b => pure b
  | none => throw (.static s!"unbound identifier {x}")

def lookupType (ctx : Ctx) (x : ID) : Except Err Ty :=
  match ctx.types.lookup x with
  | some t => pure t
  | none => throw (.static s!"unknown type {x}")

def lookupProc? (ctx : Ctx) (x : ID) : Option ProcSem := ctx.procs.lookup x

end Ctx

/-! ## Operators -/

/-- Results of arithmetic must fit the value type, as in rumur. -/
def checkOverflow (vt : ValueType) (op : String) (n : Int) : Except Err Value :=
  if vt.fits n then pure (.int n) else throw (.runtime (.overflow op))

/-- The strict binary operators. The lazy ones (`&`, `|`, `->`) are handled in
`Expr.denote`. -/
def evalBinop (vt : ValueType) (op : BinOp) (v w : Value) : Except Err Value := do
  match op with
  | "+" => checkOverflow vt "addition" ((← v.asInt) + (← w.asInt))
  | "-" => checkOverflow vt "subtraction" ((← v.asInt) - (← w.asInt))
  | "*" => checkOverflow vt "multiplication" ((← v.asInt) * (← w.asInt))
  | "/" =>
    let (a, b) := (← v.asInt, ← w.asInt)
    if b == 0 then throw (.runtime .divisionByZero)
    checkOverflow vt "division" (a.tdiv b)
  | "%" =>
    let (a, b) := (← v.asInt, ← w.asInt)
    if b == 0 then throw (.runtime .modulusByZero)
    -- `a.tmod b` lies between `a` and 0, so it always fits; in particular
    -- `MIN % -1 = 0`, which rumur special-cases to avoid C's undefined behaviour.
    return .int (a.tmod b)
  | "<" => return .bool ((← v.asInt) < (← w.asInt))
  | "<=" => return .bool ((← v.asInt) ≤ (← w.asInt))
  | ">" => return .bool ((← v.asInt) > (← w.asInt))
  | ">=" => return .bool ((← v.asInt) ≥ (← w.asInt))
  | "=" | "!=" =>
    unless v.isScalar && w.isScalar do throw (.static "only scalar values can be compared")
    return .bool (if op == "=" then v == w else v != w)
  | _ => throw (.static s!"unknown binary operator {op}")

/-- `for x := lo to hi by step`: the values lo, lo+step, ... up to hi
(down to hi if step is negative). As in rumur, the step defaults to 1, or to -1
if `hi < lo`, and a step going away from `hi` is an error. -/
def rangeValues (lo hi : Int) (step? : Option Int) : Except Err (List Value) :=
  let step := step?.getD (if hi ≥ lo then 1 else -1)
  if step == 0 then throw (.runtime .forStepZero)
  else if (lo < hi && step < 0) || (hi < lo && step > 0) then
    throw (.runtime .forStepWrongDirection)
  else
    let dist := if step > 0 then hi - lo else lo - hi
    let n := (dist / step.natAbs + 1).toNat
    pure <| (List.range n).map fun (k : Nat) => .int (lo + k * step)

/-- Out-of-range array indices are runtime errors. -/
def checkIndex (idx : Ty) (i : Value) : Except Err Unit :=
  if (idx.values.getD []).contains i then pure ()
  else throw (.runtime .indexOutOfRange)

/-- Functions are side-effect free (see `Purity.lean`), so the store after the
call is the one before it. -/
def callFunction (ctx : Ctx) (f : ID) (vs : List Value) : ExprM Value := do
  match ctx.lookupProc? f with
  | some p =>
    match ← (p.call (vs.map .val)).run' (← read) with
    | (some v, _) => pure v
    | (none, _) => throw (.static s!"procedure {f} used as a function")
  | none => throw (.static s!"unknown function {f}")

/-- The location a variable or alias name refers to; `none` for read-only
names. -/
def rootLoc? (ctx : Ctx) (x : ID) : Except Err (Option (Loc × Ty)) := do
  match ← ctx.lookup x with
  | .var slot t => pure (some ({ slot }, t))
  | .alias l t => pure (some (l, t))
  | .val _ => pure none

def ExprM.asBool (m : ExprM Value) : ExprM Bool := do (← m).asBool

def literal (vt : ValueType) (n : Int) : Except Err Value := do
  unless vt.fits n do throw (.static s!"{n} does not fit the value type {repr vt}")
  return .int n

/-! ## Expressions, designators, quantifiers and types -/

mutual

def Expr.denote : Expr → Ctx → ExprM Value
  | .integerConst n, ctx => literal ctx.cfg.valueType n
  | .designator d, ctx => do (← d.denote ctx).readDefined
  | .call f [.designator d], ctx => do
    let v ← d.denote ctx
    if f == "isundefined" && (ctx.lookupProc? f).isNone then return .bool v.isUndef
    callFunction ctx f [v]
  | .call f args, ctx => do callFunction ctx f (← Expr.denoteArgs args ctx)
  | .universal q e, ctx => do
    let (x, vs) ← q.denote ctx
    .bool <$> vs.allM fun v => (e.denote (ctx.bindVal x v)).asBool
  | .existential q e, ctx => do
    let (x, vs) ← q.denote ctx
    .bool <$> vs.anyM fun v => (e.denote (ctx.bindVal x v)).asBool
  | .binop op e₁ e₂, ctx => do
    match op with
    | "&" => if ← (e₁.denote ctx).asBool then return .bool (← (e₂.denote ctx).asBool) else return .bool false
    | "|" => if ← (e₁.denote ctx).asBool then return .bool true else return .bool (← (e₂.denote ctx).asBool)
    | "->" => if ← (e₁.denote ctx).asBool then return .bool (← (e₂.denote ctx).asBool) else return .bool true
    | _ => evalBinop ctx.cfg.valueType op (← e₁.denote ctx) (← e₂.denote ctx)
  | .negation e, ctx => do return .bool !(← (e.denote ctx).asBool)
  | .unaryMinus (.integerConst n), ctx => literal ctx.cfg.valueType (-n)
  | .unaryMinus e, ctx => do checkOverflow ctx.cfg.valueType "negation" (-(← (← e.denote ctx).asInt))
  | .conditional c e₁ e₂, ctx => do
    if ← (c.denote ctx).asBool then e₁.denote ctx else e₂.denote ctx
termination_by structural e => e

/-- Arguments passed by value. As in rumur, passing a designator does not read
it, so its value may be undefined: reading the parameter is the error. -/
def Expr.denoteArgs : List Expr → Ctx → ExprM (List Value)
  | [], _ => pure []
  | .designator d :: es, ctx => return (← d.denote ctx) :: (← Expr.denoteArgs es ctx)
  | e :: es, ctx => return (← e.denote ctx) :: (← Expr.denoteArgs es ctx)

def Designator.denote : Designator → Ctx → ExprM Value
  | .mk x sels, ctx => do
    match ← rootLoc? ctx x with
    | some (l, t) => do
      let (l, _) ← selectLoc sels ctx l t
      let s ← read
      s.read l
    | none =>
      let .val v ← ctx.lookup x | throw (.static s!"{x} is not a value")
      v.get (← evalSelectors sels ctx)

/-- Follow selectors starting from a typed location (for variables and
aliases). Index range is checked against the array's index type. -/
def selectLoc : List (ID ⊕ Expr) → Ctx → Loc → Ty → ExprM (Loc × Ty)
  | [], _, l, t => pure (l, t)
  | .inl f :: sels, ctx, l, t =>
    match t with
    | .record fts =>
      match fts.lookup f with
      | some ft => selectLoc sels ctx (l.appendField f) ft
      | none => throw (.static s!"no field {f}")
    | _ => throw (.static s!"field access .{f} on a non-record")
  | .inr e :: sels, ctx, l, t =>
    match t with
    | .array idx elem => do
      let i ← e.denote ctx
      checkIndex idx i
      selectLoc sels ctx (l.appendIndex i) elem
    | _ => throw (.static "indexing a non-array")

/-- The path denoted by a designator's selectors, for read-only names, which
have no type to check indices against (`Value.get` reports missing indices). -/
def evalSelectors : List (ID ⊕ Expr) → Ctx → ExprM (List Selector)
  | [], _ => pure []
  | .inl f :: sels, ctx => do return .field f :: (← evalSelectors sels ctx)
  | .inr e :: sels, ctx => do
    return .index (← e.denote ctx) :: (← evalSelectors sels ctx)

/-- The bound variable of a quantifier and the values it ranges over. -/
def Quantifier.denote : Quantifier → Ctx → ExprM (ID × List Value)
  | .simple x te, ctx => do
    let t ← te.denote ctx
    match t.values with
    | some vs => pure (x, vs)
    | none => throw (.static s!"cannot quantify over non-simple type {repr t}")
  | .assign x lo hi step, ctx => do
    let lo ← (← lo.denote ctx).asInt
    let hi ← (← hi.denote ctx).asInt
    let step : Option Int ← match step with
      | none => pure none
      | some e => some <$> (← e.denote ctx).asInt
    return (x, ← rangeValues lo hi step)

/-- Bounds of subranges are constant expressions, so they are evaluated without
a store. -/
def TypeExpr.denote : TypeExpr → Ctx → Except Err Ty
  | .previouslyDefined x, ctx => ctx.lookupType x
  | .integerSubrange lo hi, ctx => do
    return .range (← (← (lo.denote ctx).run #[]).asInt) (← (← (hi.denote ctx).run #[]).asInt)
  | .enum cs, _ => pure (.enum cs)
  | .record ds, ctx => .record <$> evalFields ds ctx
  | .array idx elem, ctx => do
    let idx ← idx.denote ctx
    unless idx.isSimple do throw (.static "array index type must be simple")
    return .array idx (← elem.denote ctx)
  | .scalarset n, ctx => do
    let n ← (← (n.denote ctx).run #[]).asInt
    unless 0 < n do throw (.static "bound of scalarset is not positive")
    return .scalarset n.toNat

def evalFields : List Decl → Ctx → Except Err (List (ID × Ty))
  | [], _ => pure []
  | .var xs te :: ds, ctx => do
    let t ← te.denote ctx
    return xs.map (·, t) ++ (← evalFields ds ctx)
  | _ :: _, _ => throw (.static "only variable declarations are allowed in records")

end

/-- An argument passed by value (see `Expr.denoteArgs`). -/
def Expr.denoteArg : Expr → Ctx → ExprM Value
  | .designator d, ctx => d.denote ctx
  | e, ctx => e.denote ctx

def evalCond (e : Expr) (ctx : Ctx) : ExprM Bool := (e.denote ctx).asBool

/-- The location a designator denotes; `none` if it is rooted in a read-only
name. -/
def locate? : Designator → Ctx → ExprM (Option (Loc × Ty))
  | .mk x sels, ctx => do
    match ← rootLoc? ctx x with
    | some (l, t) => some <$> selectLoc sels ctx l t
    | none => pure none

def locate (d : Designator) (ctx : Ctx) : ExprM (Loc × Ty) := do
  match ← locate? d ctx with
  | some lt => pure lt
  | none => let .mk x _ := d; throw (.static s!"{x} cannot be assigned to")

/-! ## Declarations -/

/-- Process declarations in order. Variables get fresh slots on top of the
store, initialised to undefined. -/
def declare : List Decl → Ctx → StoreM Ctx
  | [], ctx => pure ctx
  | .const x e :: ds, ctx => do
    declare ds (ctx.bindVal x (← e.denote ctx))
  | .type x te :: ds, ctx => do
    let t ← te.denote ctx
    declare ds ((ctx.bindEnumConsts te).bindType x t)
  | .var xs te :: ds, ctx => do
    let t ← te.denote ctx
    let ctx ← xs.foldlM (init := ctx.bindEnumConsts te) fun ctx x =>
      modifyGet fun s => (ctx.bind x (.var s.size t), s.push t.undefValue)
    declare ds ctx

/-- `alias x : e`: if `e` denotes a location, `x` becomes a reference to it;
otherwise `x` is bound to the value of `e`. Aliases are bound in order. -/
def bindAliases : List Alias → Ctx → ExprM Ctx
  | [], ctx => pure ctx
  | .mk x e :: as, ctx => do
    let b ← match e with
      | .designator d => do
        match ← locate? d ctx with
        | some (l, t) => pure (Binding.alias l t)
        | none => Binding.val <$> e.denote ctx
      | _ => Binding.val <$> e.denote ctx
    bindAliases as (ctx.bind x b)

/-! ## Statements -/

def writeLoc (l : Loc) (v : Value) : StoreM Unit := do
  set (← (← get).write l v)

def callProcedure (ctx : Ctx) (p : ID) (args : List Expr) : StoreM (List String) := do
  let some ps := ctx.lookupProc? p | throw (.static s!"unknown procedure {p}")
  unless ps.varParams.length == args.length do
    throw (.static s!"procedure {p}: wrong number of arguments")
  let actuals ← (ps.varParams.zip args).mapM fun
    | (true, .designator d) => do let (l, t) ← locate d ctx; pure (Arg.ref l t)
    | (true, _) => throw (.static s!"procedure {p}: var parameter needs a designator")
    | (false, e) => do return .val (← e.denoteArg ctx)
  return (← ps.call actuals).2

/-- `while`, unrolled at most `n` times. Rumur does not bound loops, so running
out is a failure of the approximation, not an error in the model. -/
def whileLoop (cond : ExprM Bool) (body : StmtM Unit) : Nat → StmtM Unit
  | 0 => do
    if ← cond then throw (.err .outOfFuel)
  | n + 1 => do
    if ← cond then
      body
      whileLoop cond body n

mutual

def Statement.denote : Statement → Ctx → StmtM Unit
  | .assignment d e, ctx => do
    let (l, t) ← locate d ctx
    let v ← e.denote ctx
    t.check v
    writeLoc l v
  | .ifstmt c thens elsifs elses, ctx => do
    if ← evalCond c ctx then Statement.denoteList thens ctx
    else execElsifs elsifs (Statement.denoteList elses ctx) ctx
  | .switchstmt e cases elses, ctx => do
    execCases (← e.denote ctx) cases (Statement.denoteList elses ctx) ctx
  | .forstmt q body, ctx => do
    let (x, vs) ← q.denote ctx
    vs.forM fun v => Statement.denoteList body (ctx.bindVal x v)
  | .whilestmt c body, ctx =>
    whileLoop (evalCond c ctx) (Statement.denoteList body ctx) ctx.cfg.loopFuel
  | .aliasstmt as body, ctx => do
    Statement.denoteList body (← bindAliases as ctx)
  | .proccall p args, ctx => do hit (← callProcedure ctx p args)
  | .clearstmt d, ctx => do
    let (l, t) ← locate d ctx
    writeLoc l t.clearValue
  | .undefine x, ctx => do
    let (l, t) ← locate (.mk x []) ctx
    writeLoc l t.undefValue
  | .errorstmt msg, _ => throw (.err (.runtime (.error msg)))
  | .assertstmt e msg, ctx => do
    unless ← evalCond e ctx do throw (.err (.runtime (.assertion msg)))
  | .assume e _, ctx => do
    unless ← evalCond e ctx do throw (.err .assumption)
  | .cover e m, ctx => do
    if ← evalCond e ctx then hit [m]
  | .putstmtexp (.designator d), ctx => do
    -- As in rumur, a designator is printed without reading it, so it may be undefined.
    if (← locate? d ctx).isNone then discard <| (Expr.designator d).denote ctx
  | .putstmtexp e, ctx => do
    let _ ← e.denote ctx
  | .putstmtstr _, _ => pure ()
  | .returnstmt none, _ => throw (.ret none)
  | .returnstmt (some e), ctx => do throw (.ret (some (← e.denote ctx)))
termination_by structural st => st

def Statement.denoteList : List Statement → Ctx → StmtM Unit
  | [], _ => pure ()
  | st :: sts, ctx => do
    st.denote ctx
    Statement.denoteList sts ctx

/-- `elsif` branches; `elses` is the (already interpreted) `else` branch. -/
def execElsifs : List (Expr × List Statement) → StmtM Unit → Ctx → StmtM Unit
  | [], elses, _ => elses
  | (c, body) :: rest, elses, ctx => do
    if ← evalCond c ctx then Statement.denoteList body ctx
    else execElsifs rest elses ctx

/-- `switch` cases: the first case listing a value equal to `v` is taken. -/
def execCases (v : Value) : List (List Expr × List Statement) → StmtM Unit → Ctx → StmtM Unit
  | [], elses, _ => elses
  | (es, body) :: rest, elses, ctx => do
    if (← es.mapM (·.denote ctx)).contains v then Statement.denoteList body ctx
    else execCases v rest elses ctx

end

/-! ## Procedures and functions -/

def bindFormals : List (ID × Bool × Ty) → List Arg → Ctx → Except Err Ctx
  | [], [], ctx => pure ctx
  | (x, false, t) :: fs, .val v :: as, ctx => do
    t.check v
    bindFormals fs as (ctx.bindVal x v)
  | (x, true, t) :: fs, .ref l t' :: as, ctx => do
    unless t == t' do throw (.static s!"var parameter {x}: type mismatch")
    bindFormals fs as (ctx.bind x (.alias l t))
  | _, _, _ => throw (.static "arguments do not match formal parameters")

/-- The meaning of a procedure (`retTy = none`) or function body, given the
context it is declared in. Locals are pushed on top of the caller's store and
popped on return. -/
def mkProcSem (ctx : Ctx) (formals : List (ID × Bool × Ty)) (retTy : Option Ty)
    (decls : List Decl) (body : List Statement) : ProcSem where
  varParams := formals.map (·.2.1)
  call args := do
    let base := (← get).size
    let ctx ← bindFormals formals args ctx
    let ctx ← declare decls ctx
    let (r, s, ms) := (Statement.denoteList body ctx).exec (← get)
    set (s.shrink base)
    match r, retTy with
    | .ok (), none | .error (.ret none), none => pure (none, ms)
    | .error (.ret (some v)), some t => do t.check v; pure (some v, ms)
    | .ok (), some _ => throw (.runtime .missingReturn)
    | .error (.ret _), _ => throw (.static "return value does not match declaration")
    | .error (.err e), _ => throw e

def evalFormals (ctx : Ctx) (fs : List Formal) : Except Err (List (ID × Bool × Ty)) :=
  fs.flatMapM fun (.mk isVar xs te) => do
    let t ← te.denote ctx
    return xs.map (·, isVar, t)

/-- The body sees the enumeration constants declared by the types of the
parameters and the result. -/
def ProcDecl.denote (ctx : Ctx) : ProcDecl → Except Err ProcSem
  | .procedure _ fs decls body => do
    let inner := fs.foldl (fun c (.mk _ _ te) => c.bindEnumConsts te) ctx
    return mkProcSem inner (← evalFormals ctx fs) none decls body
  | .function _ fs te decls body => do
    let inner := (fs.foldl (fun c (.mk _ _ te) => c.bindEnumConsts te) ctx).bindEnumConsts te
    return mkProcSem inner (← evalFormals ctx fs) (some (← te.denote ctx)) decls body

/-- The procedure environment, approximated to call depth `n`: with
`procApprox ctx ps n`, call chains (including recursion) of length at most `n`
behave as in Murphi, and longer ones fail with `Err.outOfFuel`. This is the
standard Kleene iteration for recursive definitions, cut off at `n`. All
procedures can see each other. -/
def procApprox (ctx : Ctx) (ps : List ProcDecl) : Nat → Except Err (List (ID × ProcSem))
  | 0 => pure <| ps.map fun p => (p.name, { varParams := p.varParams, call := fun _ => throw .outOfFuel })
  | n + 1 => do
    let env ← procApprox ctx ps n
    ps.mapM fun p => return (p.name, ← p.denote { ctx with procs := env })

/-! ## Notation -/

class Denotation (α : Type) (β : outParam Type) where
  denote : α → β

instance : Denotation TypeExpr (Ctx → Except Err Ty) := ⟨TypeExpr.denote⟩
instance : Denotation Expr (Ctx → ExprM Value) := ⟨Expr.denote⟩
instance : Denotation Statement (Ctx → StmtM Unit) := ⟨Statement.denote⟩
instance : Denotation ProcDecl (Ctx → Except Err ProcSem) := ⟨fun p ctx => p.denote ctx⟩

scoped notation "⟦" x "⟧" => Denotation.denote x

end Murphi
