import Murphi.Semantics.Program

/-!
# Executable exploration of the transition system

A small explicit-state explorer, used to test the semantics on examples against
rumur. It decides `TransitionSystem.Safe` and `TransitionSystem.DeadlockFree`
when it finishes within its bound on the number of states. It is written to be
proved correct rather than to be efficient: visited states are kept in a list.
-/

namespace Murphi

/-- Where an error was found. -/
inductive Failure
  /-- The program has no meaning (`Program.denote` failed). -/
  | program (e : Err)
  | startstate (name : String) (e : Err)
  /-- An invariant is false (`none`) or fails to evaluate. -/
  | invariant (name : String) (e : Option Err)
  | guard (rule : String) (e : Err)
  | action (rule : String) (e : Err)
  /-- No enabled rule leads to a different state. -/
  | deadlock
  deriving Repr

inductive CheckResult
  /-- All reachable states were explored without errors. -/
  | ok (states : Nat)
  /-- An error was found, in a given state unless it is about the whole program
  or a startstate. -/
  | error (f : Failure) (state : Option Store)
  /-- The bound on the number of states was reached before exploration finished. -/
  | incomplete (states : Nat)
  deriving Repr

namespace TransitionSystem

variable (M : TransitionSystem)

def initStates : List StartInst → Except Failure (List Store)
  | [] => pure []
  | st :: sts =>
    match st.init with
    | .ok s => return s :: (← initStates sts)
    | .error e => throw (.startstate st.name e)

def checkInvariants (s : Store) : List InvInst → Except Failure Unit
  | [] => pure ()
  | i :: is =>
    match i.holds.run s with
    | .ok true => checkInvariants s is
    | .ok false => throw (.invariant i.name none)
    | .error e => throw (.invariant i.name (some e))

/-- The states that the enabled rules lead to. -/
def successors (s : Store) : List RuleInst → Except Failure (List Store)
  | [] => pure []
  | r :: rs =>
    match r.guard.run s with
    | .error e => throw (.guard r.name e)
    | .ok false => successors s rs
    | .ok true =>
      match r.action.run s with
      | .ok ((), s') => return s' :: (← successors s rs)
      | .error e => throw (.action r.name e)

/-- The errors in a state (see `NoErrorAt`), or its successors. -/
def expand (s : Store) : Except Failure (List Store) := do
  checkInvariants s M.invariants
  successors s M.rules

/-- Add the states not seen yet to `seen` and to the end of the queue. -/
def enqueue : List Store → List Store → List Store → List Store × List Store
  | seen, queue, [] => (seen, queue)
  | seen, queue, s :: ss =>
    if s ∈ seen then enqueue seen queue ss else enqueue (s :: seen) (queue ++ [s]) ss

/-- Breadth-first search, expanding at most `fuel` states. -/
def bfs (deadlock : Bool) : Nat → List Store → List Store → CheckResult
  | _, seen, [] => .ok seen.length
  | 0, seen, _ :: _ => .incomplete seen.length
  | fuel + 1, seen, s :: queue =>
    match M.expand s with
    | .error f => .error f (some s)
    | .ok succs =>
      if deadlock && succs.all (· == s) then .error .deadlock (some s)
      else
        let (seen, queue) := enqueue seen queue succs
        bfs deadlock fuel seen queue

/-- Explore at most `maxStates` states, checking for deadlocks if `deadlock`
(rumur's `--deadlock-detection`, whose default is Murphi's definition). -/
def explore (deadlock := true) (maxStates := 10000) : CheckResult :=
  match initStates M.startstates with
  | .error f => .error f none
  | .ok inits =>
    let (seen, queue) := enqueue [] [] inits
    bfs M deadlock maxStates seen queue

end TransitionSystem

def Program.check (p : Program) (cfg : Config := {}) (deadlock := true) (maxStates := 10000) :
    CheckResult :=
  match p.denote cfg with
  | .ok M => M.explore deadlock maxStates
  | .error e => .error (.program e) none

end Murphi
