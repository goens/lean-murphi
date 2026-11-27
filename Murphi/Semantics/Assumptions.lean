import Murphi.Semantics.Purity

/-!
# Assumptions in properties

An `assume` that fails while an invariant or a top-level assumption is
evaluated makes rumur drop the state, while the semantics reports an error. So
that the two never disagree, such programs are outside the fragment. The only
way to reach an `assume` from an expression is through a call.
-/

namespace Murphi

mutual

/-- Whether a statement may run an `assume`, given the procedures and functions
that may. -/
def Statement.assumes (as : List ID) : Statement → Bool
  | .assume .. => true
  | .assignment d e => (d.calls ++ e.calls).any as.contains
  | .ifstmt c ts eis es =>
    c.calls.any as.contains || Statement.assumesList as ts || Statement.assumesElsifs as eis ||
      Statement.assumesList as es
  | .switchstmt e cs es =>
    e.calls.any as.contains || Statement.assumesCases as cs || Statement.assumesList as es
  | .forstmt q body => q.calls.any as.contains || Statement.assumesList as body
  | .whilestmt c body => c.calls.any as.contains || Statement.assumesList as body
  | .aliasstmt als body =>
    (als.flatMap fun (.mk _ e) => e.calls).any as.contains || Statement.assumesList as body
  | .proccall p args => as.contains p || (Expr.callsList args).any as.contains
  | .clearstmt d => d.calls.any as.contains
  | .assertstmt e _ | .putstmtexp e => e.calls.any as.contains
  | .returnstmt e => (Expr.callsOption e).any as.contains
  | .errorstmt _ | .putstmtstr _ | .undefine _ => false

def Statement.assumesList (as : List ID) : List Statement → Bool
  | [] => false
  | s :: ss => s.assumes as || Statement.assumesList as ss

def Statement.assumesElsifs (as : List ID) : List (Expr × List Statement) → Bool
  | [] => false
  | (c, body) :: rest =>
    c.calls.any as.contains || Statement.assumesList as body || Statement.assumesElsifs as rest

def Statement.assumesCases (as : List ID) : List (List Expr × List Statement) → Bool
  | [] => false
  | (es, body) :: rest =>
    (Expr.callsList es).any as.contains || Statement.assumesList as body ||
      Statement.assumesCases as rest

end

/-- The procedures and functions that may run an `assume`: the least fixpoint
over the call graph, as for `writers`. -/
def assumers (ps : List ProcDecl) : List ID :=
  let rec go : Nat → List ID
    | 0 => []
    | n + 1 =>
      let as := go n
      (ps.filter fun
        | .procedure _ _ _ body | .function _ _ _ _ body => Statement.assumesList as body).map
        (·.name)
  go (ps.length + 1)

mutual

/-- The expressions of the invariants and top-level assumptions. -/
def Rule.properties : Rule → List Expr
  | .invariant _ e | .assumption _ e => [e]
  | .ruleset _ rs | .aliasrule _ rs => Rule.propertiesList rs
  | .simplerule .. | .startstate .. => []

def Rule.propertiesList : List Rule → List Expr
  | [] => []
  | r :: rs => r.properties ++ Rule.propertiesList rs

end

/-- A procedure or function that may run an `assume` and is called from an
invariant or a top-level assumption. -/
def assumeInProperty? (ps : List ProcDecl) (rs : List Rule) : Option ID :=
  let as := assumers ps
  ((Rule.propertiesList rs).flatMap Expr.calls).find? as.contains

end Murphi
