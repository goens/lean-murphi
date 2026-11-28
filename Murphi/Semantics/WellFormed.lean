import Murphi.Semantics.Core
import Murphi.Semantics.Covers

/-!
# Well-formedness

A side condition on programs (`Program.WellFormed`), which `Program.check`
checks before exploring and results about the semantics may assume: rumur
rejects programs that are not well-formed, and in the programs outside the
supported fragment the semantics would potentially disagree with rumur. The
semantics itself gives a meaning to any program.

Well-formedness covers errors that rumur reports at compile time, but that the
semantics only raises when the code runs, so that a program with one on an
unreachable path would get a meaning. In particular, a well-formed program
should not raise a `static` error when it runs. The check follows rumur's
symbol resolution, type checking and validation:

* constants, variables, types and procedures share one namespace, with nested
  scopes in which a name is declared at most once (`boolean` is a keyword, and
  `true` and `false` are declared in the global scope);
* a procedure can be called after its declaration and in its own body;
* constants, range and scalarset bounds and ruleset quantifiers are constant
  expressions, which rumur evaluates at compile time, so that it also rejects
  empty ranges and constant `for` loops that do not terminate;
* returns match the kind of body, and only variables are written;
* expressions are typed as in rumur, where integers coerce to any range and
  types are otherwise compared structurally.

The fragment excludes functions with side effects (`Purity.lean`), `assume`
statements reached from properties (`Assumptions.lean`), some uses of covers
(`Covers.lean`), writes to loop and ruleset variables, which rumur allows but
the semantics binds to read-only values, and comparisons of records or arrays.
It is also stricter than rumur on `c ? a : b`, whose branches must have
compatible types: rumur takes the type of `a`, so that the value of `b` may not
fit where it is used.
-/

namespace Murphi

namespace WellFormed

/-- Static types: the types of integer expressions, which rumur gives an
unbounded range, and the types of the semantics. -/
inductive STy
  | int
  | ty (t : Ty)
  deriving DecidableEq

def STy.isInt : STy → Bool
  | .int | .ty (.range ..) => true
  | _ => false

def STy.isSimple : STy → Bool
  | .int => true
  | .ty t => t.isSimple

/-- rumur's `coerces_to`, which is symmetric. -/
def STy.coerces (a b : STy) : Bool := (a.isInt && b.isInt) || a == b

inductive Sym
  /-- A constant or enumeration constant, with its value if it can be computed. -/
  | const (v : Option Value) (t : STy)
  /-- A variable, a `var` parameter, or an alias of part of one. -/
  | var (t : STy)
  /-- A loop, quantifier or ruleset variable, or an alias of part of one. -/
  | loop (t : STy)
  /-- A value parameter, or an alias of an expression that is not constant. -/
  | val (t : STy)
  | type (t : Ty)
  /-- A procedure or function, with its parameters (`true` for `var` ones) and
  result type. -/
  | proc (params : List (Bool × Ty)) (ret : Option Ty)

/-- The scopes, innermost first. -/
abbrev Scope := List (List (ID × Sym))

def Scope.lookup (sc : Scope) (x : ID) : Option Sym :=
  sc.findSome? (·.lookup x)

abbrev CheckM := StateT Scope (ReaderT Config (Except String))

def lookupSym (x : ID) : CheckM (Option Sym) := return (← get).lookup x

def declareSym (x : ID) (s : Sym) : CheckM Unit := do
  if x == "boolean" || x == "isundefined" then throw s!"{x} is a keyword and cannot be declared"
  match ← get with
  | f :: fs =>
    if (f.lookup x).isSome then throw s!"symbol {x.quote} was previously declared"
    set (((x, s) :: f) :: fs)
  | [] => set [[(x, s)]]

/-- Run `m` in a new scope. -/
def inScope {α : Type} (m : CheckM α) : CheckM α := do
  modify ([] :: ·)
  let a ← m
  modify List.tail
  return a

/-- Constant expressions, as in rumur's `Expr::constant`, but without its
short-circuits (rumur also takes `false & e` to be constant). -/
def isConst (sc : Scope) : Expr → Bool
  | .integerConst _ => true
  | .designator (.mk x []) => match sc.lookup x with
    | some (.const ..) => true
    | _ => false
  | .binop _ a b => isConst sc a && isConst sc b
  | .negation a | .unaryMinus a => isConst sc a
  | .conditional c a b => isConst sc c && isConst sc a && isConst sc b
  | _ => false

def Sym.constValue : Sym → Value
  | .const (some v) _ => v
  | _ => .undef

/-- The context in which constant expressions are evaluated: the constants in
scope with their values. -/
def constCtx (cfg : Config) (sc : Scope) : Ctx where
  cfg
  names := sc.flatten.map fun (x, s) => (x, .val s.constValue)

/-- Evaluate an expression with the constants in scope. -/
def evalConst (e : Expr) : CheckM (Except Err Value) := do
  return (e.denote (constCtx (← read) (← get))).run #[]

/-- The value of a constant expression, if it evaluates. -/
def fold (e : Expr) : CheckM (Option Value) := do
  if !isConst (← get) e then return none
  return (← evalConst e).toOption

/-- The value of a constant integer expression, which rumur needs at compile
time. -/
def foldInt (e : Expr) (what : String) : CheckM Int := do
  unless isConst (← get) e do throw s!"{what} is not a constant"
  match ← evalConst e with
  | .ok (.int n) => pure n
  | .ok _ => throw s!"{what} is not an integer"
  | .error err => throw s!"{what} cannot be evaluated: {err}"

/-- rumur rejects `for` loops whose step is 0, or goes away from a constant upper
bound. -/
def checkStep (lo hi : Expr) (step : Option Expr) : CheckM Unit := do
  let step ← match step with
    | none => pure (some (Value.int 1))
    | some e => fold e
  if let some (.int 0) := step then throw "infinite loop due to 0 step"
  if let (some (.int l), some (.int h), some (.int s)) := (← fold lo, ← fold hi, step) then
    if (l < h && s < 0) || (h < l && 0 < s) then throw "infinite loop due to inverted step"

def expect (b : Bool) (msg : String) : CheckM Unit := unless b do throw msg

def expectBool (t : STy) (what : String) : CheckM Unit :=
  expect (t == .ty .bool) s!"{what} is not a boolean"

def expectInt (t : STy) (what : String) : CheckM Unit :=
  expect t.isInt s!"{what} is not an integer"

/-- The parameters and result type of a function called with `n` arguments. -/
def checkCall (f : ID) (n : Nat) : CheckM (List (Bool × Ty) × Ty) := do
  match ← lookupSym f with
  | some (.proc ps (some t)) =>
    unless ps.length == n do throw s!"wrong number of arguments to {f.quote}"
    pure (ps, t)
  | some (.proc _ none) => throw s!"procedure {f.quote} called in an expression"
  | some _ => throw s!"{f.quote} is not a function"
  | none => throw s!"unknown function {f.quote}"

/-- The type of a name used in an expression. -/
def rootType (x : ID) : CheckM STy := do
  match ← lookupSym x with
  | some (.const _ t) | some (.var t) | some (.loop t) | some (.val t) => pure t
  | some _ => throw s!"{x.quote} is not a value"
  | none => throw s!"unknown symbol {x.quote}"

/-- The type of a name that is written. -/
def writableType (x : ID) : CheckM STy := do
  match ← lookupSym x with
  | some (.var t) => pure t
  | some (.loop _) =>
    throw s!"writing the loop or ruleset variable {x.quote} (outside the supported fragment)"
  | some (.const ..) | some (.val _) => throw s!"{x.quote} is read-only"
  | some _ => throw s!"{x.quote} is not a value"
  | none => throw s!"unknown symbol {x.quote}"

mutual

def typeOf : Expr → CheckM STy
  -- rumur wraps literals that do not fit the value type.
  | .integerConst n => do
    expect ((← read).valueType.fits n) s!"the literal {n} does not fit the value type"
    return .int
  | .designator d => typeOfDesignator d
  | .call f [.designator d] => do
    if f == "isundefined" && (← lookupSym f).isNone then
      expect (← typeOfDesignator d).isSimple "complex type used in isundefined"
      return .ty .bool
    let (ps, t) ← checkCall f 1
    match ps with
    | [(true, pt)] => expect ((← writeDesignator d) == .ty pt) "a var argument has a different type"
    | _ =>
      let pt := (ps.head?.map (·.2)).getD .bool
      expect ((← typeOfDesignator d).coerces (.ty pt)) "an argument has an incompatible type"
    return .ty t
  | .call f args => do
    if f == "isundefined" && (← lookupSym f).isNone then
      throw "isundefined of an expression that is not a designator"
    let (ps, t) ← checkCall f args.length
    checkArgs ps args
    return .ty t
  | .universal q e | .existential q e => inScope do
    checkQuantifier false q
    expectBool (← typeOf e) "the body of a quantifier"
    return .ty .bool
  | .binop op a b => do
    let ta ← typeOf a
    let tb ← typeOf b
    match op with
    | "&" | "|" | "->" =>
      expectBool ta "an operand of a logical operator"
      expectBool tb "an operand of a logical operator"
      return .ty .bool
    | "<" | "<=" | ">" | ">=" =>
      expect (ta.isInt && tb.isInt) "expressions are not comparable"
      return .ty .bool
    | "=" | "!=" =>
      expect (ta.coerces tb) "expressions are not comparable"
      expect (ta.isSimple && tb.isSimple)
        "comparison of records or arrays (outside the supported fragment)"
      return .ty .bool
    | "+" | "-" | "*" | "/" | "%" =>
      expectInt ta "an operand of an arithmetic operator"
      expectInt tb "an operand of an arithmetic operator"
      return .int
    | _ => throw s!"unknown operator {op}"
  | .negation a => do
    expectBool (← typeOf a) "the argument of !"
    return .ty .bool
  | .unaryMinus (.integerConst n) => do
    expect ((← read).valueType.fits (-n)) s!"the literal {-n} does not fit the value type"
    return .int
  | .unaryMinus a => do
    expectInt (← typeOf a) "the argument of -"
    return .int
  | .conditional c a b => do
    expectBool (← typeOf c) "the condition of ?:"
    let ta ← typeOf a
    expect (ta.coerces (← typeOf b)) "the branches of ?: have incompatible types"
    return ta

/-- Arguments against the parameters of a call. -/
def checkArgs : List (Bool × Ty) → List Expr → CheckM Unit
  | (true, t) :: ps, .designator d :: args => do
    expect ((← writeDesignator d) == .ty t) "a var argument has a different type"
    checkArgs ps args
  | (true, _) :: _, _ :: _ => throw "a var argument is not a designator"
  | (false, t) :: ps, e :: args => do
    expect ((← typeOf e).coerces (.ty t)) "an argument has an incompatible type"
    checkArgs ps args
  | _, _ => pure ()

def typeOfDesignator : Designator → CheckM STy
  | .mk x sels => do typeOfSelectors sels (← rootType x)

/-- The type of a designator that is written. -/
def writeDesignator : Designator → CheckM STy
  | .mk x sels => do typeOfSelectors sels (← writableType x)

def typeOfSelectors : List (ID ⊕ Expr) → STy → CheckM STy
  | [], t => pure t
  | .inl f :: sels, t => do
    match t with
    | .ty (.record fts) =>
      match fts.lookup f with
      | some ft => typeOfSelectors sels (.ty ft)
      | none => throw s!"no field named {f.quote}"
    | _ => throw "left hand side of field expression is not a record"
  | .inr e :: sels, t => do
    let ti ← typeOf e
    match t with
    | .ty (.array idx elem) =>
      expect (ti.coerces (.ty idx)) "array indexed using an expression of incorrect type"
      typeOfSelectors sels (.ty elem)
    | _ => throw "indexing something that is not an array"

/-- `ruleset`: whether the bounds must be constant. -/
def checkQuantifier (ruleset : Bool) : Quantifier → CheckM Unit
  | .simple x te => do
    -- As in rumur, the enumeration constants declared in the type are not bound.
    let t ← checkType te
    expect t.isSimple "quantifier over a type that is not simple"
    declareSym x (.loop (.ty t))
  | .assign x lo hi step => do
    expectInt (← typeOf lo) "the lower bound of a quantifier"
    expectInt (← typeOf hi) "the upper bound of a quantifier"
    if let some s := step then expectInt (← typeOf s) "the step of a quantifier"
    let sc ← get
    if ruleset && !(isConst sc lo && isConst sc hi && (step.map (isConst sc)).getD true) then
      throw "non-constant quantifier expression as ruleset parameter"
    checkStep lo hi step
    declareSym x (.loop .int)

/-- The type a type expression denotes (see `TypeExpr.denote`). -/
def checkType : TypeExpr → CheckM Ty
  | .previouslyDefined x => do
    match ← lookupSym x with
    | some (.type t) => pure t
    | _ => throw s!"unknown type {x.quote}"
  | .integerSubrange lo hi => do
    expectInt (← typeOf lo) "the lower bound of a range"
    expectInt (← typeOf hi) "the upper bound of a range"
    let l ← foldInt lo "the lower bound of a range"
    let h ← foldInt hi "the upper bound of a range"
    if h < l then throw "upper bound of range is less than lower bound"
    return .range l h
  | .enum cs => pure (.enum cs)
  | .record ds => .record <$> checkFields [] ds
  | .array idx elem => do
    let ti ← checkType idx
    expect ti.isSimple "array indices must be simple types"
    return .array ti (← checkType elem)
  | .scalarset n => do
    expectInt (← typeOf n) "the bound of a scalarset"
    let k ← foldInt n "the bound of a scalarset"
    unless 0 < k do throw "bound of scalarset is not positive"
    return .scalarset k.toNat

/-- Record fields, given the names of the fields before them. -/
def checkFields (seen : List ID) : List Decl → CheckM (List (ID × Ty))
  | [] => pure []
  | .var xs te :: ds => do
    let t ← checkType te
    let seen ← xs.foldlM (init := seen) fun seen x => do
      if seen.contains x then throw s!"duplicate field name {x.quote}"
      pure (x :: seen)
    return xs.map (·, t) ++ (← checkFields seen ds)
  | _ :: _ => throw "only variable declarations are allowed in records"

end

mutual
def enumLits : TypeExpr → List (List ID)
  | .enum cs => [cs]
  | .record ds => enumLitsDecls ds
  | .array i e => enumLits i ++ enumLits e
  | _ => []

def enumLitsDecls : List Decl → List (List ID)
  | [] => []
  | .var _ te :: ds => enumLits te ++ enumLitsDecls ds
  | _ :: ds => enumLitsDecls ds
end

/-- Declare the enumeration constants of a type expression, once its type is
evaluated (see `Ctx.bindEnumConsts`). -/
def declareEnums (te : TypeExpr) : CheckM Unit :=
  (enumLits te).forM fun cs => cs.forM fun c => declareSym c (.const (some (.enum c)) (.ty (.enum cs)))

def checkDecls : List Decl → CheckM Unit
  | [] => pure ()
  | .const x e :: ds => do
    let t ← typeOf e
    unless isConst (← get) e do throw s!"definition of constant {x.quote} is not a constant"
    -- rumur evaluates constants without overflow checks and wraps the result
    -- to the value type, where the semantics reports the overflow.
    match ← evalConst e with
    | .ok v => declareSym x (.const (some v) t)
    | .error err => throw s!"the value of constant {x.quote} cannot be evaluated: {err}"
    checkDecls ds
  | .type x te :: ds => do
    let t ← checkType te
    declareEnums te
    declareSym x (.type t)
    checkDecls ds
  | .var xs te :: ds => do
    let t ← checkType te
    declareEnums te
    xs.forM (declareSym · (.var (.ty t)))
    checkDecls ds

/-- The kind of an alias of `e`: aliases of designators inherit the kind of the
name they are rooted in. -/
def aliasSym (e : Expr) : CheckM Sym := do
  let t ← typeOf e
  match e with
  | .designator (.mk x sels) =>
    match ← lookupSym x with
    | some (.var _) => pure (.var t)
    | some (.loop _) => pure (.loop t)
    | some (.const v _) => pure (if sels.isEmpty then .const v t else .val t)
    | _ => pure (.val t)
  | e => do if isConst (← get) e then return .const (← fold e) t else return .val t

def checkAliases : List Alias → CheckM Unit
  | [] => pure ()
  | .mk x e :: as => do
    declareSym x (← aliasSym e)
    checkAliases as

inductive Body
  | rule
  | procedure
  | function (ret : Ty)

mutual

def checkStmt (k : Body) : Statement → CheckM Unit
  | .assignment d e => do
    let t ← writeDesignator d
    expect ((← typeOf e).coerces t) "invalid assignment from incompatible type"
  | .ifstmt c ts eis es => do
    expectBool (← typeOf c) "the condition of an if statement"
    checkStmts k ts
    checkElsifs k eis
    checkStmts k es
  | .switchstmt e cs es => do
    let t ← typeOf e
    expect t.isSimple "switch expression has complex type"
    checkCases k t cs
    checkStmts k es
  | .forstmt q body => inScope do
    checkQuantifier false q
    checkStmts k body
  | .whilestmt c body => do
    expectBool (← typeOf c) "the condition of a while loop"
    checkStmts k body
  | .aliasstmt as body => inScope do
    checkAliases as
    checkStmts k body
  | .proccall p args => do
    match ← lookupSym p with
    | some (.proc ps _) =>
      unless ps.length == args.length do throw s!"wrong number of arguments to {p.quote}"
      checkArgs ps args
    | some _ => throw s!"{p.quote} is not a procedure"
    | none => throw s!"unknown procedure {p.quote}"
  | .clearstmt d => discard (writeDesignator d)
  | .errorstmt _ | .putstmtstr _ => pure ()
  | .assertstmt e _ | .assume e _ | .cover e _ => do expectBool (← typeOf e) "a property"
  | .putstmtexp e => discard (typeOf e)
  | .returnstmt none => do
    if k matches .function _ then throw "empty return statement in a function"
  | .returnstmt (some e) => do
    match k with
    | .rule => throw "return statement in rule or startstate returns a value"
    | .procedure => throw "statement returns a value from a procedure"
    | .function t =>
      expect ((← typeOf e).coerces (.ty t)) "returning incompatible typed value from a function"
  | .undefine x => discard (writeDesignator (.mk x []))

def checkStmts (k : Body) : List Statement → CheckM Unit
  | [] => pure ()
  | st :: sts => do checkStmt k st; checkStmts k sts

def checkElsifs (k : Body) : List (Expr × List Statement) → CheckM Unit
  | [] => pure ()
  | (c, body) :: rest => do
    expectBool (← typeOf c) "the condition of an if statement"
    checkStmts k body
    checkElsifs k rest

/-- `switch` cases, for a scrutinee of type `t`. -/
def checkCases (k : Body) (t : STy) : List (List Expr × List Statement) → CheckM Unit
  | [] => pure ()
  | (es, body) :: rest => do
    es.forM fun e => do
      expect ((← typeOf e).coerces t) "expression in case cannot be compared to switch expression"
    checkStmts k body
    checkCases k t rest

end

def checkProc (p : ProcDecl) : CheckM Unit := do
  let (retTe, decls) := match p with
    | .procedure _ _ decls _ => (none, decls)
    | .function _ _ te decls _ => (some te, decls)
  let sym ← inScope do
    let params ← p.formals.flatMapM fun (.mk isVar xs te) => do
      let t ← checkType te
      return xs.map fun x => (x, isVar, t)
    let ret ← retTe.mapM checkType
    p.formals.forM fun (.mk _ _ te) => declareEnums te
    retTe.forM declareEnums
    let sym := Sym.proc (params.map (·.2)) ret
    -- The procedure is declared before its parameters, to allow recursion.
    declareSym p.name sym
    params.forM fun (x, isVar, t) => declareSym x (if isVar then .var (.ty t) else .val (.ty t))
    checkDecls decls
    checkStmts (match ret with | some t => .function t | none => .procedure) p.body
    return sym
  declareSym p.name sym

mutual

def checkRule : Rule → CheckM Unit
  | .simplerule _ guard decls body => inScope do
    if let some g := guard then expectBool (← typeOf g) "the guard of a rule"
    checkDecls decls
    checkStmts .rule body
  | .startstate _ decls body => inScope do
    checkDecls decls
    checkStmts .rule body
  | .invariant _ e | .assumption _ e | .cover _ e | .liveness _ e => do
    expectBool (← typeOf e) "a property"
  | .ruleset qs rs => inScope do
    qs.forM (checkQuantifier true)
    checkRules rs
  | .aliasrule as rs => inScope do
    checkAliases as
    checkRules rs

def checkRules : List Rule → CheckM Unit
  | [] => pure ()
  | r :: rs => do checkRule r; checkRules rs

end

def builtins : List (ID × Sym) :=
  [("false", .const (some (.bool false)) (.ty .bool)), ("true", .const (some (.bool true)) (.ty .bool)),
   ("boolean", .type .bool)]

end WellFormed

open WellFormed in
/-- Check that a program is well-formed and in the fragment, or say why not. -/
def Program.checkWellFormed (p : Program) (cfg : Config) : Except String Unit := do
  let check : CheckM Unit := do
    checkDecls p.decls
    p.procdecls.forM checkProc
    checkRules p.rules
  discard <| (check.run [builtins]).run cfg
  if let f :: _ := impureFunctions p.procdecls then
    throw s!"function {f} has side effects (outside the supported fragment)"
  if let some f := assumeInProperty? p.procdecls p.rules then
    throw s!"function {f} may run an assume in a property (outside the supported fragment)"
  if let some why := coversUnsupported? p then
    throw s!"{why} (outside the supported fragment)"

def Program.WellFormed (p : Program) (cfg : Config) : Prop :=
  p.checkWellFormed cfg = .ok ()

instance (p : Program) (cfg : Config) : Decidable (p.WellFormed cfg) :=
  match h : p.checkWellFormed cfg with
  | .ok () => isTrue h
  | .error _ => isFalse (by simp [Program.WellFormed, h])

end Murphi
