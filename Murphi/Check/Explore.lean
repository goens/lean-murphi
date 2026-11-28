import Murphi.Semantics.Program
import Murphi.Semantics.WellFormed

/-!
# Executable exploration of the transition system

A small explicit-state explorer, used to test the semantics on examples against
rumur. It decides `TransitionSystem.Safe`, `TransitionSystem.DeadlockFree`,
`TransitionSystem.CoversHit` and `TransitionSystem.Live` when it finishes within
its bound on the number of states. It is written to be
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
  /-- An assumption fails to evaluate in a state that a startstate or rule leads to. -/
  | assumption (name : String) (e : Err)
  /-- A global cover or liveness property fails to evaluate. -/
  | property (name : String) (e : Err)
  /-- No enabled rule leads to a different state. -/
  | deadlock
  deriving Repr

inductive CheckResult
  /-- All reachable states were explored without errors, every cover was hit and
  every liveness property holds. -/
  | ok (states : Nat)
  /-- All reachable states were explored without errors, but a cover was never hit. -/
  | notHit (cover : String)
  /-- All reachable states were explored without errors and every cover was hit,
  but a liveness property does not hold. -/
  | notLive (property : String)
  /-- An error was found, in a given state unless it is about the whole program
  or a startstate. -/
  | error (f : Failure) (state : Option Store)
  /-- The bound on the number of states was reached before exploration finished. -/
  | incomplete (states : Nat)
  deriving Repr

/-- Whether a check evaluates to `true`. -/
def isOkTrue {ε : Type} : Except ε Bool → Bool
  | .ok b => b
  | .error _ => false

namespace TransitionSystem

variable (M : TransitionSystem)

/-- The initial states that satisfy the assumptions. -/
def initStates : List StartInst → Except Failure (List Store)
  | [] => pure []
  | st :: sts =>
    match st.init with
    | .ok s =>
      match assumptionsHold s M.assumptions with
      | .ok true => return s :: (← initStates sts)
      | .ok false => initStates sts
      | .error (name, e) => throw (.assumption name e)
    | .error .assumption => initStates sts
    | .error e => throw (.startstate st.name e)

def checkInvariants (s : Store) : List InvInst → Except Failure Unit
  | [] => pure ()
  | i :: is =>
    match i.holds.run s with
    | .ok true => checkInvariants s is
    | .ok false => throw (.invariant i.name none)
    | .error e => throw (.invariant i.name (some e))

def checkProperties (s : Store) : List InvInst → Except Failure Unit
  | [] => pure ()
  | c :: cs =>
    match c.holds.run s with
    | .ok _ => checkProperties s cs
    | .error e => throw (.property c.name e)

/-- The states that the enabled rules lead to. -/
def successors (s : Store) : List RuleInst → Except Failure (List Store)
  | [] => pure []
  | r :: rs =>
    match r.guard.run s with
    | .error .assumption => successors s rs
    | .error e => throw (.guard r.name e)
    | .ok false => successors s rs
    | .ok true =>
      match r.action.run s with
      | .ok ((), s') => return s' :: (← successors s rs)
      | .error .assumption => successors s rs
      | .error e => throw (.action r.name e)

/-- The states among `ss` that satisfy the assumptions. -/
def filterAssumed : List Store → Except Failure (List Store)
  | [] => pure []
  | s :: ss =>
    match assumptionsHold s M.assumptions with
    | .ok true => return s :: (← filterAssumed ss)
    | .ok false => filterAssumed ss
    | .error (name, e) => throw (.assumption name e)

/-- The errors in a state (see `NoErrorAt`), or the states its rules lead to and
those of them that satisfy the assumptions. -/
def expand (s : Store) : Except Failure (List Store × List Store) := do
  checkInvariants s M.invariants
  checkProperties s (M.covers ++ M.liveness)
  let succs ← successors s M.rules
  return (succs, ← M.filterAssumed succs)

/-- Add the states not seen yet to `seen` and to the end of the queue. -/
def enqueue : List Store → List Store → List Store → List Store × List Store
  | seen, queue, [] => (seen, queue)
  | seen, queue, s :: ss =>
    if s ∈ seen then enqueue seen queue ss else enqueue (s :: seen) (queue ++ [s]) ss

/-- Breadth-first search, expanding at most `fuel` states. The result is the
states seen, or the result of the check if it ends otherwise. -/
def bfs (deadlock : Bool) : Nat → List Store → List Store → Except CheckResult (List Store)
  | _, seen, [] => .ok seen
  | 0, seen, _ :: _ => .error (.incomplete seen.length)
  | fuel + 1, seen, s :: queue =>
    match M.expand s with
    | .error f => .error (.error f (some s))
    | .ok (succs, kept) =>
      if deadlock && succs.all (· == s) then .error (.error .deadlock (some s))
      else
        let (seen, queue) := enqueue seen queue kept
        bfs deadlock fuel seen queue

/-- The covers hit from the given states (see `Hit`). -/
def hits (states : List Store) : List String :=
  M.startstates.flatMap (fun st =>
    match st.start with
    | .ok (ms, s) => if isOkTrue (assumptionsHold s M.assumptions) then ms else []
    | .error _ => []) ++
  states.flatMap fun s =>
    (M.covers.filter (isOkTrue <| ·.holds.run s)).map (·.name) ++
    M.rules.flatMap fun r =>
      if isOkTrue (r.guard.run s) then
        match r.run.run s with
        | .ok (ms, s') => if isOkTrue (assumptionsHold s' M.assumptions) then ms else []
        | .error _ => []
      else []

/-- The states a step leads to from `s`, if it has no error. -/
def keptSuccs (s : Store) : List Store :=
  match M.expand s with
  | .ok (_, kept) => kept
  | .error _ => []

/-- The states among `states` that can reach `set`, adding those with a step
into it until there are no more, in at most `fuel` rounds. -/
def reaching (states : List Store) : Nat → List Store → Option (List Store)
  | 0, _ => none
  | fuel + 1, set =>
    let new := states.filter fun s => s ∉ set && (M.keptSuccs s).any (· ∈ set)
    if new.isEmpty then some set else reaching states fuel (new ++ set)

/-- Check that every state in `states` can reach a state satisfying each of the
liveness properties `ls`. -/
def checkLive (states : List Store) : List InvInst → Except CheckResult Unit
  | [] => pure ()
  | l :: ls =>
    match M.reaching states (states.length + 1) (states.filter (isOkTrue <| l.holds.run ·)) with
    | none => throw (.incomplete states.length)
    | some set => if states.all (· ∈ set) then checkLive states ls else throw (.notLive l.name)

/-- The checks once all reachable `states` are explored without error: covers,
then liveness properties, as in rumur. -/
def finish (states : List Store) : CheckResult :=
  match M.coverNames.find? (· ∉ M.hits states) with
  | some m => .notHit m
  | none =>
    match M.checkLive states M.liveness with
    | .error r => r
    | .ok () => .ok states.length

/-- Explore at most `maxStates` states, checking for deadlocks if `deadlock`
(rumur's `--deadlock-detection`, whose default is Murphi's definition). -/
def explore (deadlock := true) (maxStates := 10000) : CheckResult :=
  match M.initStates M.startstates with
  | .error f => .error f none
  | .ok inits =>
    match bfs M deadlock maxStates (enqueue [] [] inits).1 (enqueue [] [] inits).2 with
    | .error r => r
    | .ok states => M.finish states

end TransitionSystem

/-- Check a program as rumur does: reject it if it is not well-formed, and
explore its transition system otherwise. -/
def Program.check (p : Program) (cfg : Config := {}) (deadlock := true) (maxStates := 10000) :
    CheckResult :=
  match p.checkWellFormed cfg with
  | .error why => .error (.program (.static why)) none
  | .ok () =>
    match p.denote cfg with
    | .ok M => M.explore deadlock maxStates
    | .error e => .error (.program e) none

end Murphi
