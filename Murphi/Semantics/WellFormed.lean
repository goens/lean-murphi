import Murphi.Semantics.Core
import Murphi.Semantics.Covers

/-!
# Well-formedness

A side condition on programs (`Program.WellFormed`), which `Program.check`
checks before exploring and results about the semantics may assume: rumur rejects programs that are not
well-formed, and in the programs outside the supported fragment the semantics
would potentially disagree with rumur. The semantics itself gives a meaning to any program.

Well-formedness covers errors that rumur reports at compile time, but that the
semantics only raises when the code runs, so that a program with one on an
unreachable path would get a meaning. The check follows rumur's symbol
resolution and validation:

* constants, variables, types and procedures share one namespace, with nested
  scopes in which a name is declared at most once (`boolean` is a keyword, and
  `true` and `false` are declared in the global scope);
* a procedure can be called after its declaration and in its own body;
* constants, range and scalarset bounds and ruleset quantifiers are constant
  expressions, which rumur evaluates at compile time, so that it also rejects
  empty ranges and constant `for` loops that do not terminate;
* returns match the kind of body, and only variables are written.

The fragment excludes functions with side effects (`Purity.lean`), `assume`
statements reached from properties (`Assumptions.lean`), some uses of covers
(`Covers.lean`), and writes to loop and ruleset variables, which rumur allows but
the semantics binds to read-only values.
-/

namespace Murphi

namespace WellFormed

inductive Sym
  /-- A constant or enumeration constant, with its value if it can be computed. -/
  | const (v : Option Value)
  /-- A variable, a `var` parameter, or an alias of part of one. -/
  | var
  /-- A loop, quantifier or ruleset variable, or an alias of part of one. -/
  | loop
  /-- A value parameter, or an alias of an expression that is not constant. -/
  | val
  | type
  /-- A procedure or function, with `true` for each `var` parameter. -/
  | proc (function : Bool) (varParams : List Bool)

/-- The scopes, innermost first. -/
abbrev Scope := List (List (ID × Sym))

def Scope.lookup (sc : Scope) (x : ID) : Option Sym :=
  sc.findSome? (·.lookup x)

abbrev CheckM := StateT Scope (ReaderT Config (Except String))

def lookupSym (x : ID) : CheckM (Option Sym) := return (← get).lookup x

def declareSym (x : ID) (s : Sym) : CheckM Unit := do
  if x == "boolean" then throw "boolean is a keyword and cannot be declared"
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
    | some (.const _) => true
    | _ => false
  | .binop _ a b => isConst sc a && isConst sc b
  | .negation a | .unaryMinus a => isConst sc a
  | .conditional c a b => isConst sc c && isConst sc a && isConst sc b
  | _ => false

/-- The value of a constant expression, if it evaluates. -/
def fold (e : Expr) : CheckM (Option Value) := do
  let sc ← get
  if !isConst sc e then return none
  let names := sc.flatten.map fun (x, s) => (x, Binding.val <| match s with
    | .const (some v) => v
    | _ => .undef)
  return ((e.denote { cfg := ← read, names }).run #[]).toOption

/-- rumur rejects `for` loops whose step is 0, or goes away from a constant upper
bound. -/
def checkStep (lo hi : Expr) (step : Option Expr) : CheckM Unit := do
  let step ← match step with
    | none => pure (some (Value.int 1))
    | some e => fold e
  if let some (.int 0) := step then throw "infinite loop due to 0 step"
  if let (some (.int l), some (.int h), some (.int s)) := (← fold lo, ← fold hi, step) then
    if (l < h && s < 0) || (h < l && 0 < s) then throw "infinite loop due to inverted step"

def checkCall (f : ID) (n : Nat) : CheckM Unit := do
  match ← lookupSym f with
  | some (.proc true vps) =>
    unless vps.length == n do throw s!"wrong number of arguments to {f.quote}"
  | some (.proc false _) => throw s!"procedure {f.quote} called in an expression"
  | some _ => throw s!"{f.quote} is not a function"
  | none => throw s!"unknown function {f.quote}"

mutual

def checkExpr : Expr → CheckM Unit
  | .integerConst _ => pure ()
  | .designator d => checkDesignator d
  | .call f [.designator d] => do
    unless f == "isundefined" && (← lookupSym f).isNone do checkCall f 1
    checkDesignator d
  | .call f args => do
    if f == "isundefined" && (← lookupSym f).isNone then
      throw "isundefined of an expression that is not a designator"
    checkCall f args.length
    checkExprs args
  | .universal q e | .existential q e => inScope do
    checkQuantifier false q
    checkExpr e
  | .binop _ a b => do checkExpr a; checkExpr b
  | .negation a | .unaryMinus a => checkExpr a
  | .conditional c a b => do checkExpr c; checkExpr a; checkExpr b

def checkExprs : List Expr → CheckM Unit
  | [] => pure ()
  | e :: es => do checkExpr e; checkExprs es

def checkDesignator : Designator → CheckM Unit
  | .mk x sels => do
    match ← lookupSym x with
    | some (.const _) | some .var | some .loop | some .val => pure ()
    | some _ => throw s!"{x.quote} is not a value"
    | none => throw s!"unknown symbol {x.quote}"
    checkSelectors sels

def checkSelectors : List (ID ⊕ Expr) → CheckM Unit
  | [] => pure ()
  | .inl _ :: sels => checkSelectors sels
  | .inr e :: sels => do checkExpr e; checkSelectors sels

/-- `ruleset`: whether the bounds must be constant. -/
def checkQuantifier (ruleset : Bool) : Quantifier → CheckM Unit
  | .simple x te => do
    -- rumur discards the enumeration constants declared in the type.
    inScope (checkType te)
    declareSym x .loop
  | .assign x lo hi step => do
    checkExpr lo
    checkExpr hi
    if let some s := step then checkExpr s
    let sc ← get
    if ruleset && !(isConst sc lo && isConst sc hi && (step.map (isConst sc)).getD true) then
      throw "non-constant quantifier expression as ruleset parameter"
    checkStep lo hi step
    declareSym x .loop

def checkType : TypeExpr → CheckM Unit
  | .previouslyDefined x => do
    match ← lookupSym x with
    | some .type => pure ()
    | _ => throw s!"unknown type {x.quote}"
  | .integerSubrange lo hi => do
    checkExpr lo
    checkExpr hi
    let sc ← get
    unless isConst sc lo && isConst sc hi do throw "bound of range is not a constant"
    if let (some (.int l), some (.int h)) := (← fold lo, ← fold hi) then
      if h < l then throw "upper bound of range is less than lower bound"
  | .enum cs => cs.forM fun c => declareSym c (.const (some (.enum c)))
  | .record ds => checkFields [] ds
  | .array idx elem => do checkType idx; checkType elem
  | .scalarset n => do
    checkExpr n
    unless isConst (← get) n do throw "bound of scalarset is not a constant"
    if let some (.int k) := ← fold n then
      unless 0 < k do throw "bound of scalarset is not positive"

/-- Record fields, given the names of the fields before them. -/
def checkFields (seen : List ID) : List Decl → CheckM Unit
  | [] => pure ()
  | .var xs te :: ds => do
    checkType te
    let seen ← xs.foldlM (init := seen) fun seen x => do
      if seen.contains x then throw s!"duplicate field name {x.quote}"
      pure (x :: seen)
    checkFields seen ds
  | _ :: _ => throw "only variable declarations are allowed in records"

end

def checkDecls : List Decl → CheckM Unit
  | [] => pure ()
  | .const x e :: ds => do
    checkExpr e
    unless isConst (← get) e do throw s!"definition of constant {x.quote} is not a constant"
    declareSym x (.const (← fold e))
    checkDecls ds
  | .type x te :: ds => do
    checkType te
    declareSym x .type
    checkDecls ds
  | .var xs te :: ds => do
    checkType te
    xs.forM (declareSym · .var)
    checkDecls ds

/-- The kind of an alias of `e`: aliases of designators inherit the kind of the
name they are rooted in. -/
def aliasSym : Expr → CheckM Sym
  | .designator (.mk x sels) => do
    match ← lookupSym x with
    | some .var => pure .var
    | some .loop => pure .loop
    | some (.const v) => pure (if sels.isEmpty then .const v else .val)
    | _ => pure .val
  | e => do if isConst (← get) e then return .const (← fold e) else return .val

def checkAliases : List Alias → CheckM Unit
  | [] => pure ()
  | .mk x e :: as => do
    checkExpr e
    declareSym x (← aliasSym e)
    checkAliases as

def checkWrite (d : Designator) : CheckM Unit := do
  checkDesignator d
  let .mk x _ := d
  match ← lookupSym x with
  | some .var => pure ()
  | some .loop => throw s!"writing the loop or ruleset variable {x.quote} (outside the supported fragment)"
  | _ => throw s!"{x.quote} is read-only"

def checkArgs : List Bool → List Expr → CheckM Unit
  | true :: vps, .designator d :: args => do checkWrite d; checkArgs vps args
  | true :: _, _ :: _ => throw "a var argument is not a designator"
  | false :: vps, e :: args => do checkExpr e; checkArgs vps args
  | _, _ => pure ()

inductive Body
  | rule
  | procedure
  | function

mutual

def checkStmt (k : Body) : Statement → CheckM Unit
  | .assignment d e => do checkWrite d; checkExpr e
  | .ifstmt c ts eis es => do
    checkExpr c
    checkStmts k ts
    checkElsifs k eis
    checkStmts k es
  | .switchstmt e cs es => do
    checkExpr e
    checkCases k cs
    checkStmts k es
  | .forstmt q body => inScope do
    checkQuantifier false q
    checkStmts k body
  | .whilestmt c body => do checkExpr c; checkStmts k body
  | .aliasstmt as body => inScope do
    checkAliases as
    checkStmts k body
  | .proccall p args => do
    match ← lookupSym p with
    | some (.proc _ vps) =>
      unless vps.length == args.length do throw s!"wrong number of arguments to {p.quote}"
      checkArgs vps args
    | some _ => throw s!"{p.quote} is not a procedure"
    | none => throw s!"unknown procedure {p.quote}"
  | .clearstmt d => checkWrite d
  | .errorstmt _ | .putstmtstr _ => pure ()
  | .assertstmt e _ | .assume e _ | .cover e _ | .putstmtexp e => checkExpr e
  | .returnstmt none => do
    if k matches .function then throw "empty return statement in a function"
  | .returnstmt (some e) => do
    match k with
    | .rule => throw "return statement in rule or startstate returns a value"
    | .procedure => throw "statement returns a value from a procedure"
    | .function => checkExpr e
  | .undefine x => checkWrite (.mk x [])

def checkStmts (k : Body) : List Statement → CheckM Unit
  | [] => pure ()
  | st :: sts => do checkStmt k st; checkStmts k sts

def checkElsifs (k : Body) : List (Expr × List Statement) → CheckM Unit
  | [] => pure ()
  | (c, body) :: rest => do
    checkExpr c
    checkStmts k body
    checkElsifs k rest

def checkCases (k : Body) : List (List Expr × List Statement) → CheckM Unit
  | [] => pure ()
  | (es, body) :: rest => do
    checkExprs es
    checkStmts k body
    checkCases k rest

end

def checkProc (p : ProcDecl) : CheckM Unit := do
  let (k, ret, decls) := match p with
    | .procedure _ _ decls _ => (Body.procedure, none, decls)
    | .function _ _ te decls _ => (Body.function, some te, decls)
  let sym := Sym.proc (k matches .function) p.varParams
  inScope do
    for .mk _ _ te in p.formals do checkType te
    if let some te := ret then checkType te
    -- The procedure is declared before its parameters, to allow recursion.
    declareSym p.name sym
    for .mk isVar xs _ in p.formals do
      xs.forM (declareSym · (if isVar then .var else .val))
    checkDecls decls
    checkStmts k p.body
  declareSym p.name sym

mutual

def checkRule : Rule → CheckM Unit
  | .simplerule _ guard decls body => inScope do
    if let some g := guard then checkExpr g
    checkDecls decls
    checkStmts .rule body
  | .startstate _ decls body => inScope do
    checkDecls decls
    checkStmts .rule body
  | .invariant _ e | .assumption _ e | .cover _ e | .liveness _ e => checkExpr e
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
  [("false", .const (some (.bool false))), ("true", .const (some (.bool true))), ("boolean", .type)]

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
