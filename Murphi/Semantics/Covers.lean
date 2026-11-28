import Murphi.Semantics.Assumptions

/-!
# Covers

A cover is identified by its message: a global cover (`cover "m" e` among the
rules) is hit when a reachable state satisfies `e`, and a statement cover when
a transition runs it with `e` true. Only valid transitions count: the rule
completes and its state satisfies the assumptions. rumur also counts statement
covers in transitions that a failed assumption discards, so programs where this
could make a difference are outside the fragment, along with programs with a
cover without a message, or where a statement cover would run in a function,
whose calls in expressions do not record it. Programs with two covers with the
same message are rejected by `Program.denote`, which keeps that a message
identifies a cover in `TransitionSystem.coverNames_nodup`.
-/

namespace Murphi

def Statement.isCover : Statement → Bool
  | .cover .. => true
  | _ => false

mutual

/-- The messages of the cover statements, in order. -/
def Statement.covers : Statement → List String
  | .cover _ m => [m]
  | .ifstmt _ ts eis es =>
    Statement.coversList ts ++ Statement.coversElsifs eis ++ Statement.coversList es
  | .switchstmt _ cs es => Statement.coversCases cs ++ Statement.coversList es
  | .forstmt _ body | .whilestmt _ body | .aliasstmt _ body => Statement.coversList body
  | _ => []

def Statement.coversList : List Statement → List String
  | [] => []
  | st :: sts => st.covers ++ Statement.coversList sts

def Statement.coversElsifs : List (Expr × List Statement) → List String
  | [] => []
  | (_, body) :: rest => Statement.coversList body ++ Statement.coversElsifs rest

def Statement.coversCases : List (List Expr × List Statement) → List String
  | [] => []
  | (_, body) :: rest => Statement.coversList body ++ Statement.coversCases rest

end

mutual

/-- The messages of the global covers and cover statements, in order, and
whether they are statements; `""` for a global cover without one. -/
def Rule.covers : Rule → List (String × Bool)
  | .simplerule _ _ _ body | .startstate _ _ body => (Statement.coversList body).map (·, true)
  | .cover m _ => [(m.getD "", false)]
  | .ruleset _ rs | .aliasrule _ rs => Rule.coversList rs
  | .invariant .. | .assumption .. | .liveness .. => []

def Rule.coversList : List Rule → List (String × Bool)
  | [] => []
  | r :: rs => r.covers ++ Rule.coversList rs

end

mutual

def Rule.hasAssume : Rule → Bool
  | .simplerule _ _ _ body | .startstate _ _ body => Statement.runsList Statement.isAssume [] body
  | .assumption .. => true
  | .ruleset _ rs | .aliasrule _ rs => Rule.hasAssumeList rs
  | .invariant .. | .cover .. | .liveness .. => false

def Rule.hasAssumeList : List Rule → Bool
  | [] => false
  | r :: rs => r.hasAssume || Rule.hasAssumeList rs

end

/-- The messages of all covers of a program, in the order rumur reports them. -/
def Program.covers (p : Program) : List String :=
  p.procdecls.flatMap (Statement.coversList ·.body) ++ (Rule.coversList p.rules).map (·.1)

/-- Why the covers of a program are outside the fragment, if they are. -/
def coversUnsupported? (p : Program) : Option String :=
  let ms := p.covers
  let stmtCovers := p.procdecls.any (Statement.runsList Statement.isCover [] ·.body) ||
    (Rule.coversList p.rules).any (·.2)
  if ms.contains "" then some "a cover without a message"
  else if let some f := (runners Statement.isCover p.procdecls).find? fun f =>
      p.procdecls.any fun | .function g .. => g == f | _ => false then
    some s!"a cover statement in function {f}"
  else if stmtCovers && (Rule.hasAssumeList p.rules ||
      p.procdecls.any (Statement.runsList Statement.isAssume [] ·.body)) then
    some "cover statements in a program with assumptions"
  else none

end Murphi
