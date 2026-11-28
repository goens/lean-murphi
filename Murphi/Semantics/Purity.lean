import Murphi.Syntax.AST

/-!
# Side-effect-free functions

The supported fragment excludes functions with side effects, so that
expressions denote functions of the store that do not change it. This is
decided statically, following rumur's `Function::is_pure`: a function is pure
if it has no `var` parameters, does not write a global variable (directly, or
through an alias, a `var` argument or a called procedure), and only calls pure
functions.

To lift the restriction later, expressions would get a stateful semantics, and
this analysis would justify a lemma that pure expressions leave the store
unchanged, so that reasoning about pure code can ignore the state.
-/

namespace Murphi

def ProcDecl.name : ProcDecl → ID
  | .procedure x .. | .function x .. => x

def ProcDecl.formals : ProcDecl → List Formal
  | .procedure _ fs .. | .function _ fs .. => fs

def ProcDecl.varParams (p : ProcDecl) : List Bool :=
  p.formals.flatMap fun (.mk isVar xs _) => xs.map fun _ => isVar

/-! ## Calls in expressions -/

mutual

def Expr.calls : Expr → List ID
  | .designator d => d.calls
  | .integerConst _ => []
  | .call f args => f :: Expr.callsList args
  | .universal q e | .existential q e => q.calls ++ e.calls
  | .binop _ e₁ e₂ => e₁.calls ++ e₂.calls
  | .negation e => e.calls
  | .unaryMinus e => e.calls
  | .conditional c e₁ e₂ => c.calls ++ e₁.calls ++ e₂.calls

def Expr.callsList : List Expr → List ID
  | [] => []
  | e :: es => e.calls ++ Expr.callsList es

def Expr.callsOption : Option Expr → List ID
  | none => []
  | some e => e.calls

def Designator.calls : Designator → List ID
  | .mk _ sels => Designator.callsSels sels

def Designator.callsSels : List (ID ⊕ Expr) → List ID
  | [] => []
  | .inl _ :: sels => Designator.callsSels sels
  | .inr e :: sels => e.calls ++ Designator.callsSels sels

def Quantifier.calls : Quantifier → List ID
  | .simple _ t => t.calls
  | .assign _ lo hi step => lo.calls ++ hi.calls ++ Expr.callsOption step

def TypeExpr.calls : TypeExpr → List ID
  | .previouslyDefined _ | .enum _ => []
  | .integerSubrange lo hi => lo.calls ++ hi.calls
  | .record ds => Decl.callsList ds
  | .array i e => i.calls ++ e.calls
  | .scalarset n => n.calls

def Decl.calls : Decl → List ID
  | .const _ e => e.calls
  | .type _ t | .var _ t => t.calls

def Decl.callsList : List Decl → List ID
  | [] => []
  | d :: ds => d.calls ++ Decl.callsList ds

end

/-! ## Writes to globals in statements -/

/-- Which names in scope are local to the procedure being analysed. Names that
are not in scope are globals. -/
abbrev Scope := List (ID × Bool)

def Scope.isLocal (scope : Scope) (x : ID) : Bool := (scope.lookup x).getD false

def Designator.root : Designator → ID
  | .mk x _ => x

/-- An alias is local if it refers to (part of) a local name. Aliases of other
expressions are read-only values, so they count as local. -/
def Scope.addAliases (scope : Scope) (as : List Alias) : Scope :=
  as.foldl (init := scope) fun scope (.mk x e) =>
    match e with
    | .designator d => (x, scope.isLocal d.root) :: scope
    | _ => (x, true) :: scope

/-- A summary of a program's procedures and functions for the analysis. -/
structure ProcInfo where
  /-- The procedures and functions that may write globals. -/
  writers : List ID
  /-- `true` for each `var` parameter. -/
  varParams : ID → List Bool

def ProcInfo.callsWriter (info : ProcInfo) (calls : List ID) : Bool :=
  calls.any info.writers.contains

/-- A procedure call writes globals if the procedure does, or if a non-local
designator is passed as a `var` argument. -/
def ProcInfo.callWrites (info : ProcInfo) (scope : Scope) (p : ID) (args : List Expr) : Bool :=
  info.writers.contains p || ((info.varParams p).zip args).any fun
    | (true, .designator d) => !scope.isLocal d.root
    | _ => false

mutual

def Statement.writesGlobal (info : ProcInfo) (scope : Scope) : Statement → Bool
  | .assignment d e => !scope.isLocal d.root || info.callsWriter (d.calls ++ e.calls)
  | .ifstmt c ts eis es =>
    info.callsWriter c.calls || Statement.writesGlobalList info scope ts ||
      Statement.writesGlobalElsifs info scope eis || Statement.writesGlobalList info scope es
  | .switchstmt e cs es =>
    info.callsWriter e.calls || Statement.writesGlobalCases info scope cs ||
      Statement.writesGlobalList info scope es
  | .forstmt q body =>
    let x := match q with | .simple x _ | .assign x .. => x
    info.callsWriter q.calls || Statement.writesGlobalList info ((x, true) :: scope) body
  | .whilestmt c body => info.callsWriter c.calls || Statement.writesGlobalList info scope body
  | .aliasstmt as body =>
    info.callsWriter (as.flatMap fun (.mk _ e) => e.calls) ||
      Statement.writesGlobalList info (scope.addAliases as) body
  | .proccall p args => info.callWrites scope p args || info.callsWriter (Expr.callsList args)
  | .clearstmt d => !scope.isLocal d.root || info.callsWriter d.calls
  | .undefine x => !scope.isLocal x
  | .assertstmt e _ | .assume e _ | .cover e _ | .putstmtexp e => info.callsWriter e.calls
  | .returnstmt e => info.callsWriter (Expr.callsOption e)
  | .errorstmt _ | .putstmtstr _ => false

def Statement.writesGlobalList (info : ProcInfo) (scope : Scope) : List Statement → Bool
  | [] => false
  | s :: ss => s.writesGlobal info scope || Statement.writesGlobalList info scope ss

def Statement.writesGlobalElsifs (info : ProcInfo) (scope : Scope) :
    List (Expr × List Statement) → Bool
  | [] => false
  | (c, body) :: rest =>
    info.callsWriter c.calls || Statement.writesGlobalList info scope body ||
      Statement.writesGlobalElsifs info scope rest

def Statement.writesGlobalCases (info : ProcInfo) (scope : Scope) :
    List (List Expr × List Statement) → Bool
  | [] => false
  | (es, body) :: rest =>
    info.callsWriter (Expr.callsList es) || Statement.writesGlobalList info scope body ||
      Statement.writesGlobalCases info scope rest

end

/-- Formals (including `var` formals, whose writes are accounted for at the
call site) and local declarations are local. -/
def ProcDecl.writesGlobal (info : ProcInfo) (p : ProcDecl) : Bool :=
  match p with
  | .procedure _ fs ds body | .function _ fs _ ds body =>
    let formalNames := fs.flatMap fun (.mk _ xs _) => xs
    let localNames := ds.flatMap fun
      | .const x _ | .type x _ => [x]
      | .var xs _ => xs
    let scope := (formalNames ++ localNames).map (·, true)
    let typeCalls := fs.flatMap (fun (.mk _ _ t) => t.calls) ++ Decl.callsList ds ++
      (match p with | .function _ _ t .. => t.calls | _ => [])
    info.callsWriter typeCalls || Statement.writesGlobalList info scope body

/-- The procedures and functions that may write globals: the least fixpoint
over the call graph, reached after at most one round per procedure. -/
def writers (ps : List ProcDecl) : List ID :=
  let varParams (x : ID) := ((ps.find? (·.name == x)).map (·.varParams)).getD []
  let rec go : Nat → List ID
    | 0 => []
    | n + 1 =>
      let info := { writers := go n, varParams }
      (ps.filter (·.writesGlobal info)).map (·.name)
  go (ps.length + 1)

/-- The functions that have `var` parameters or may write globals. -/
def impureFunctions (ps : List ProcDecl) : List ID :=
  let ws := writers ps
  ps.filterMap fun p =>
    match p with
    | .function x .. => if p.varParams.any id || ws.contains x then some x else none
    | .procedure .. => none

end Murphi
