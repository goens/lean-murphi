import Murphi.Semantics.Core
import Murphi.Semantics.Covers

/-!
# Semantics of Murphi programs

A Murphi program denotes a transition system over states (the values of the
global variables, a `Store` with one slot per global):

* each `startstate` gives an initial state (or an error),
* each rule instance gives a guard and an action on states,
* each invariant gives a predicate on states,
* each assumption (a top-level `assume`, a rumur extension) gives a predicate
  on states; states that do not satisfy it are dropped,
* each global cover (a rumur extension) gives a predicate on states, and
  startstates and actions are labelled with the cover statements they hit,
* each liveness property (a rumur extension) gives a predicate on states that
  must stay reachable.

Rulesets are expanded: `ruleset i : T do R endruleset` gives one copy of `R`
for every value of `T`, with `i` bound to that value, as Murphi does. Aliases
around rules are evaluated in the state the rule is applied to.

A startstate, guard or action that ends in a failed `assume` statement
(`Err.assumption`) has no result, which is not an error.

`TransitionSystem.Safe` states what Murphi checks when it reports no errors:
every reachable state satisfies every invariant, and no startstate, guard,
action, assumption, cover or liveness property fails.
`TransitionSystem.CoversHit` states that every cover is hit, which rumur checks
after that, and then `TransitionSystem.Live`, that the liveness properties hold.
-/

namespace Murphi

structure RuleInst where
  name : String
  guard : ExprM Bool
  /-- The action, with the covers it hits. -/
  run : StoreM (List String)

def RuleInst.action (r : RuleInst) : StoreM Unit := discard r.run

structure StartInst where
  name : String
  /-- The initial state, with the covers hit on the way. -/
  start : Except Err (List String × Store)

def StartInst.init (st : StartInst) : Except Err Store := Prod.snd <$> st.start

structure InvInst where
  name : String
  holds : ExprM Bool

structure Rules where
  rules : List RuleInst := []
  startstates : List StartInst := []
  invariants : List InvInst := []
  assumptions : List InvInst := []
  covers : List InvInst := []
  liveness : List InvInst := []

instance : Append Rules where
  append r₁ r₂ := ⟨r₁.rules ++ r₂.rules, r₁.startstates ++ r₂.startstates,
    r₁.invariants ++ r₂.invariants, r₁.assumptions ++ r₂.assumptions, r₁.covers ++ r₂.covers,
    r₁.liveness ++ r₂.liveness⟩

/-- Run a rule body: local declarations go on top of the store and are popped
again afterwards, leaving only the `globals` slots. A `return` ends the body.
The result is the list of covers hit. -/
def denoteBody (globals : Nat) (decls : List Decl) (body : List Statement) (ctx : Ctx) :
    StoreM (List String) := do
  let ctx ← declare decls ctx
  let (r, s, ms) := (Statement.denoteList body ctx).exec (← get)
  set (s.shrink globals)
  match r with
  | .ok () | .error (.ret none) => pure ms
  | .error (.ret (some _)) => throw (.static "return statement in rule or startstate returns a value")
  | .error (.err e) => throw e

/-- The bindings of a list of ruleset quantifiers: one list of bindings per
combination of values. Later quantifiers may refer to earlier ones. -/
def quantBindings : List Quantifier → Ctx → Except Err (List (List (ID × Value)))
  | [], _ => pure [[]]
  | q :: qs, ctx => do
    let (x, vs) ← (q.denote ctx).run #[]
    let bss ← vs.mapM fun v => do
      return (← quantBindings qs (ctx.bindVal x v)).map ((x, v) :: ·)
    return bss.flatten

def instanceName (name : String) (bs : List (ID × Value)) : String :=
  if bs.isEmpty then name
  else name ++ ", " ++ ", ".intercalate (bs.map fun (x, v) => s!"{x}:{reprStr v}")

mutual

/-- Rules, given:
* `globals`: the number of global variables,
* `init`: the initial store (all globals undefined),
* `ctx`: the static context (used to expand rulesets),
* `pre`: the context in which the rule is evaluated, in the state it is
  applied to (this adds the bindings of enclosing aliases),
* `bs`: the ruleset bindings so far, for naming instances. -/
def Rule.denote (globals : Nat) (init : Store) :
    Rule → Ctx → ExprM Ctx → List (ID × Value) → Except Err Rules
  | .simplerule name guard decls body, _, pre, bs => pure {
      rules := [{
        name := instanceName (name.getD "") bs
        guard := do
          match guard with
          | none => pure true
          | some g => evalCond g (← pre)
        run := do denoteBody globals decls body (← pre) }] }
  | .startstate name decls body, _, pre, bs => pure {
      startstates := [{
        name := instanceName (name.getD "") bs
        start := (do denoteBody globals decls body (← pre) : StoreM _).run init }] }
  | .invariant name e, _, pre, bs => pure {
      invariants := [{
        name := instanceName (name.getD "") bs
        holds := do evalCond e (← pre) }] }
  | .assumption name e, _, pre, bs => pure {
      assumptions := [{
        name := instanceName (name.getD "") bs
        holds := do evalCond e (← pre) }] }
  -- A cover in a ruleset is one cover, hit by any of its instances.
  | .cover name e, _, pre, _ => pure {
      covers := [{
        name := name.getD ""
        holds := do evalCond e (← pre) }] }
  -- Unlike a cover, each instance in a ruleset is a property; rumur reports
  -- them by the message alone.
  | .liveness name e, _, pre, _ => pure {
      liveness := [{
        name := name.getD ""
        holds := do evalCond e (← pre) }] }
  | .ruleset qs rs, ctx, pre, bs => do
    let bss ← quantBindings qs ctx
    let insts ← bss.mapM fun bs' =>
      Rule.denoteList globals init rs (ctx.bindVals bs') (do return (← pre).bindVals bs') (bs ++ bs')
    return insts.foldl (· ++ ·) {}
  | .aliasrule as rs, ctx, pre, bs =>
    -- Quantifier bounds may use aliases of constants. Aliases that need the
    -- state are bound only when the rules are applied.
    let ctx := as.foldl (fun ctx a => ((bindAliases [a] ctx).run init).toOption.getD ctx) ctx
    Rule.denoteList globals init rs ctx (do bindAliases as (← pre)) bs
termination_by structural r => r

def Rule.denoteList (globals : Nat) (init : Store) :
    List Rule → Ctx → ExprM Ctx → List (ID × Value) → Except Err Rules
  | [], _, _, _ => pure {}
  | r :: rs, ctx, pre, bs => do
    return (← r.denote globals init ctx pre bs) ++ (← Rule.denoteList globals init rs ctx pre bs)

end

structure TransitionSystem where
  /-- The global variables, in slot order. -/
  globals : List (ID × Ty)
  startstates : List StartInst
  rules : List RuleInst
  invariants : List InvInst
  /-- States that do not satisfy these are dropped (`assume` at the top level). -/
  assumptions : List InvInst
  /-- The global covers, named by their messages. -/
  covers : List InvInst
  /-- The messages of all covers, global and statements, in source order. -/
  coverNames : List String
  /-- A message identifies a cover (rumur identifies them by their position). -/
  coverNames_nodup : coverNames.Nodup
  /-- The liveness properties, one per ruleset instance. -/
  liveness : List InvInst

/-- The denotation of a program. Fails only if the program is ill-formed
(or if constant declarations fail to evaluate). -/
def Program.denote (p : Program) (cfg : Config := {}) : Except Err TransitionSystem := do
  let ctx : Ctx := { cfg }
  let (ctx, init) ← (declare p.decls ctx).run #[]
  if let f :: _ := impureFunctions p.procdecls then
    throw (.static s!"function {f} has side effects (outside the supported fragment)")
  if let some f := assumeInProperty? p.procdecls p.rules then
    throw (.static s!"function {f} may run an assume in a property (outside the supported fragment)")
  if let some why := coversUnsupported? p then
    throw (.static s!"{why} (outside the supported fragment)")
  let ctx := { ctx with procs := ← procApprox ctx p.procdecls cfg.depth }
  let globals := (ctx.names.filterMap fun
    | (x, .var _ t) => some (x, t)
    | _ => none).reverse
  let rs ← Rule.denoteList init.size init p.rules ctx (pure ctx) []
  if h : p.covers.Nodup then
    return { globals, startstates := rs.startstates, rules := rs.rules, invariants := rs.invariants,
             assumptions := rs.assumptions, covers := rs.covers, coverNames := p.covers,
             coverNames_nodup := h, liveness := rs.liveness }
  else
    let m := (p.covers.find? fun m => p.covers.count m > 1).getD ""
    throw (.static s!"two covers with the message {m.quote} (outside the supported fragment)")

instance : Denotation Rule (Nat → Store → Ctx → ExprM Ctx → List (ID × Value) → Except Err Rules) :=
  ⟨fun r globals init => r.denote globals init⟩
instance : Denotation Program (Config → Except Err TransitionSystem) := ⟨fun p cfg => p.denote cfg⟩

namespace TransitionSystem

variable (M : TransitionSystem)

/-- Whether a state satisfies the assumptions, or the name of the one that fails
to evaluate. As in rumur, they are evaluated in order and the first that is
false decides, so an error in a later one is not reached. -/
def assumptionsHold (s : Store) : List InvInst → Except (String × Err) Bool
  | [] => pure true
  | a :: as =>
    match a.holds.run s with
    | .ok true => assumptionsHold s as
    | .ok false => pure false
    | .error e => throw (a.name, e)

/-- One rule firing: the rule is enabled and its action ends normally. -/
def Fires (s s' : Store) : Prop :=
  ∃ r ∈ M.rules, r.guard.run s = .ok true ∧ r.action.run s = .ok ((), s')

/-- A rule firing that leads to a state satisfying the assumptions. -/
structure Step (s s' : Store) : Prop where
  fires : M.Fires s s'
  assumed : assumptionsHold s' M.assumptions = .ok true

inductive Reachable : Store → Prop
  | start {st s} : st ∈ M.startstates → st.init = .ok s →
      assumptionsHold s M.assumptions = .ok true → Reachable s
  | step {s s'} : Reachable s → M.Step s s' → Reachable s'

/-- A computation ends normally or in a failed `assume`. -/
inductive EndsOk {α : Type} : Except Err α → Prop
  | ok (a : α) : EndsOk (.ok a)
  | assume : EndsOk (.error .assumption)

/-- A startstate without error. -/
inductive StartOk (st : StartInst) : Prop
  /-- It gives a state whose assumptions evaluate. -/
  | init {s} : st.init = .ok s → (∃ b, assumptionsHold s M.assumptions = .ok b) → StartOk st
  | assume : st.init = .error .assumption → StartOk st

/-- No error in rule `r` in state `s`: its guard evaluates and, if it is enabled,
its action ends normally. -/
structure RuleOkAt (r : RuleInst) (s : Store) : Prop where
  guard : EndsOk (r.guard.run s)
  action : r.guard.run s = .ok true → EndsOk (r.action.run s)

/-- No error in a given state. -/
structure NoErrorAt (s : Store) : Prop where
  invariants : ∀ i ∈ M.invariants, i.holds.run s = .ok true
  /-- The global covers and liveness properties evaluate. -/
  properties : ∀ c ∈ M.covers ++ M.liveness, ∃ b, c.holds.run s = .ok b
  rules : ∀ r ∈ M.rules, RuleOkAt r s
  /-- The assumptions evaluate in the states the rules lead to. -/
  assumptions : ∀ s', M.Fires s s' → ∃ b, assumptionsHold s' M.assumptions = .ok b

/-- The property Murphi checks (without deadlock detection): all startstates
succeed and no error is reachable. -/
structure Safe : Prop where
  starts : ∀ st ∈ M.startstates, M.StartOk st
  noError : ∀ s, M.Reachable s → M.NoErrorAt s

/-- Deadlock freedom. Murphi calls a state deadlocked if no rule leads to a state
different from it. As in rumur, a rule counts even if its state is dropped by an
assumption. -/
def DeadlockFree : Prop :=
  ∀ s, M.Reachable s → ∃ s', M.Fires s s' ∧ s' ≠ s

/-- A firing of rule `r` that hits the covers `ms` and leads to a state
satisfying the assumptions. -/
structure StepWith (r : RuleInst) (ms : List String) (s s' : Store) : Prop where
  mem : r ∈ M.rules
  enabled : r.guard.run s = .ok true
  run : r.run.run s = .ok (ms, s')
  assumed : assumptionsHold s' M.assumptions = .ok true

/-- The cover with message `m` is hit. Startstates and steps whose state is
dropped by an assumption do not count. -/
inductive Hit (m : String) : Prop
  /-- A reachable state satisfies the global cover. -/
  | global {c s} : c ∈ M.covers → c.name = m → M.Reachable s → c.holds.run s = .ok true → Hit m
  /-- A startstate runs the cover statement with a true condition. -/
  | start {st ms s} : st ∈ M.startstates → st.start = .ok (ms, s) →
      assumptionsHold s M.assumptions = .ok true → m ∈ ms → Hit m
  /-- A step from a reachable state runs the cover statement with a true condition. -/
  | step {r ms s s'} : M.Reachable s → M.StepWith r ms s s' → m ∈ ms → Hit m

/-- Every cover is hit. -/
def CoversHit : Prop :=
  ∀ m ∈ M.coverNames, M.Hit m

/-- A state satisfying `p` can be reached from `s` (`EF p` in CTL). -/
inductive CanReach (p : InvInst) : Store → Prop
  | here {s} : p.holds.run s = .ok true → CanReach p s
  | step {s s'} : M.Step s s' → CanReach p s' → CanReach p s

/-- The liveness properties hold: from every reachable state, a state
satisfying each of them can be reached. This is `AG EF p` in CTL, as rumur
checks it, which is weaker than LTL's `G F p`: a path may avoid `p` forever. -/
def Live : Prop :=
  ∀ l ∈ M.liveness, ∀ s, M.Reachable s → M.CanReach l s

end TransitionSystem

end Murphi
