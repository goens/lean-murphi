import Murphi.Semantics.Program

/-!
# Executable exploration of the transition system

A small explicit-state explorer, used to test the semantics on examples
against what Murphi reports. It is not meant to be efficient (visited states are
kept in a list).
-/

namespace Murphi

inductive CheckResult
  /-- All reachable states were explored without errors. -/
  | ok (states : Nat)
  /-- An error was found, possibly in a given state. -/
  | error (msg : String) (state : Option Store)
  /-- The state bound was reached before exploration finished. -/
  | incomplete (states : Nat)
  deriving Repr

namespace TransitionSystem

variable (M : TransitionSystem)

/-- Errors in a state, and its successors. -/
def expand (s : Store) : Except String (List Store) := do
  for i in M.invariants do
    match i.holds.run s with
    | .ok true => pure ()
    | .ok false => throw s!"invariant \"{i.name}\" failed"
    | .error e => throw s!"invariant \"{i.name}\": {e}"
  M.rules.filterMapM fun r => do
    match r.guard.run s with
    | .error e => throw s!"guard of rule \"{r.name}\": {e}"
    | .ok false => pure none
    | .ok true =>
      match r.action.run s with
      | .ok ((), s') => pure (some s')
      | .error e => throw s!"rule \"{r.name}\": {e}"

/-- Breadth-first exploration of at most `maxStates` states. -/
def explore (maxStates : Nat := 10000) : CheckResult := Id.run do
  let mut seen : Array Store := #[]
  let mut queue : List Store := []
  for st in M.startstates do
    match st.init with
    | .ok s => if !seen.contains s then seen := seen.push s; queue := queue ++ [s]
    | .error e => return .error s!"startstate \"{st.name}\": {e}" none
  for _ in [0:maxStates] do
    match queue with
    | [] => return .ok seen.size
    | s :: rest =>
      queue := rest
      match M.expand s with
      | .error msg => return .error msg (some s)
      | .ok succs =>
        for s' in succs do
          if !seen.contains s' then
            seen := seen.push s'
            queue := queue ++ [s']
  return if queue.isEmpty then .ok seen.size else .incomplete seen.size

end TransitionSystem

def Program.check (p : Program) (cfg : Config := {}) (maxStates : Nat := 10000) : CheckResult :=
  match p.denote cfg with
  | .ok M => M.explore maxStates
  | .error e => .error (toString e) none

end Murphi
