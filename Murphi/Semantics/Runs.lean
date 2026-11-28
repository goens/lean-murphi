import Murphi.Semantics.Purity

/-!
# Statements that code may run

Whether code may run a statement of a given kind (an `assume`, a `cover`),
directly or through the procedures and functions it calls. Used to keep
programs whose semantics would disagree with rumur outside the fragment.
-/

namespace Murphi

mutual

/-- Whether a statement may run one satisfying `p`, given the procedures and
functions `fs` that may. -/
def Statement.runs (p : Statement → Bool) (fs : List ID) (st : Statement) : Bool :=
  p st || match st with
  | .assignment d e => (d.calls ++ e.calls).any fs.contains
  | .ifstmt c ts eis es =>
    c.calls.any fs.contains || Statement.runsList p fs ts || Statement.runsElsifs p fs eis ||
      Statement.runsList p fs es
  | .switchstmt e cs es =>
    e.calls.any fs.contains || Statement.runsCases p fs cs || Statement.runsList p fs es
  | .forstmt q body => q.calls.any fs.contains || Statement.runsList p fs body
  | .whilestmt c body => c.calls.any fs.contains || Statement.runsList p fs body
  | .aliasstmt als body =>
    (als.flatMap fun (.mk _ e) => e.calls).any fs.contains || Statement.runsList p fs body
  | .proccall q args => fs.contains q || (Expr.callsList args).any fs.contains
  | .clearstmt d => d.calls.any fs.contains
  | .assertstmt e _ | .assume e _ | .cover e _ | .putstmtexp e => e.calls.any fs.contains
  | .returnstmt e => (Expr.callsOption e).any fs.contains
  | .errorstmt _ | .putstmtstr _ | .undefine _ => false

def Statement.runsList (p : Statement → Bool) (fs : List ID) : List Statement → Bool
  | [] => false
  | st :: sts => st.runs p fs || Statement.runsList p fs sts

def Statement.runsElsifs (p : Statement → Bool) (fs : List ID) :
    List (Expr × List Statement) → Bool
  | [] => false
  | (c, body) :: rest =>
    c.calls.any fs.contains || Statement.runsList p fs body || Statement.runsElsifs p fs rest

def Statement.runsCases (p : Statement → Bool) (fs : List ID) :
    List (List Expr × List Statement) → Bool
  | [] => false
  | (es, body) :: rest =>
    (Expr.callsList es).any fs.contains || Statement.runsList p fs body ||
      Statement.runsCases p fs rest

end

def ProcDecl.body : ProcDecl → List Statement
  | .procedure _ _ _ body | .function _ _ _ _ body => body

/-- The procedures and functions that may run a statement satisfying `p`: the
least fixpoint over the call graph, as for `writers`. -/
def runners (p : Statement → Bool) (ps : List ProcDecl) : List ID :=
  let rec go : Nat → List ID
    | 0 => []
    | n + 1 =>
      let fs := go n
      (ps.filter fun q => Statement.runsList p fs q.body).map (·.name)
  go (ps.length + 1)

end Murphi
