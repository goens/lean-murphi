import Murphi.Semantics.Runs

/-!
# Assumptions in properties

An `assume` that fails while an invariant, a top-level assumption, a global
cover or a liveness property is evaluated makes rumur drop the state, while the
semantics reports an error. So that the two never disagree, such programs are outside the fragment.
The only way to reach an `assume` from an expression is through a call.
-/

namespace Murphi

def Statement.isAssume : Statement → Bool
  | .assume .. => true
  | _ => false

mutual

/-- The expressions of the invariants, top-level assumptions, global covers and
liveness properties. -/
def Rule.properties : Rule → List Expr
  | .invariant _ e | .assumption _ e | .cover _ e | .liveness _ e => [e]
  | .ruleset _ rs | .aliasrule _ rs => Rule.propertiesList rs
  | .simplerule .. | .startstate .. => []

def Rule.propertiesList : List Rule → List Expr
  | [] => []
  | r :: rs => r.properties ++ Rule.propertiesList rs

end

/-- A function that may run an `assume` and is called from a property. -/
def assumeInProperty? (ps : List ProcDecl) (rs : List Rule) : Option ID :=
  let fs := runners Statement.isAssume ps
  ((Rule.propertiesList rs).flatMap Expr.calls).find? fs.contains

end Murphi
