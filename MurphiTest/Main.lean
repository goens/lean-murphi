import MurphiTest.Programs
import MurphiTest.Domain
import MurphiTest.EDSL
import MurphiTest.Semantics
import MurphiTest.Roundtrip
import Murphi.Check.Explore

/-!
# Differential testing against rumur

`lake test` runs every model in `tests/rumur` and `tests/rumur-suite` through
rumur and through the semantics (`Program.check`), and checks both against the
expected outcomes in the file `expected` of each directory:

```
counter                 ok 4
int-int8-literal-wraps  error out-of-range value
  lean reject -- a literal that does not fit is a static error
state-reorder           skip -- only meaningful in rumur's debug mode
```

The first line of a model is rumur's outcome, read from the output of the
generated checker. For models that mention scalarsets, it is the outcome with
`--symmetry-reduction off`, as the semantics has no symmetry reduction; rumur
with symmetry reduction must then give the same result, with any number of
states. An indented `lean` line follows where the semantics is
expected to differ, with the reason, or `lean skip` where it cannot read the
model. Without one, the semantics must agree with rumur. A `lean` line that no
longer applies, because the semantics agrees with rumur or can read a model it
skips, is a failure too.

`lake test -- --update` rewrites the rumur lines from the actual outcomes and
keeps the `lean` lines, except those that no longer apply. Other arguments restrict the run to the models whose
path ends in one of them. The rumur binary and the C compiler are taken from
`RUMUR` and `CC`, as in `run.sh`.
-/

namespace Murphi.DiffTest

/-- The outcome of checking a model, as far as it is compared with rumur. -/
inductive Outcome
  /-- Rejected before exploration: an ill-formed model, or outside the fragment. -/
  | reject
  | ok (states : Nat)
  /-- An error in the model, as rumur describes it without names and locations. -/
  | error (msg : String)
  /-- No result: a bound was reached, or the checker could not be built. -/
  | inconclusive (why : String)
  deriving BEq

def Outcome.toString : Outcome → String
  | .reject => "reject"
  | .ok n => s!"ok {n}"
  | .error msg => s!"error {msg}"
  | .inconclusive why => s!"inconclusive {why}"

/-- Whether two outcomes agree up to the number of states. -/
def Outcome.sameResult : Outcome → Outcome → Bool
  | .ok _, .ok _ => true
  | o, o' => o == o'

def Outcome.parse (s : String) : Option Outcome :=
  match s.splitOn " " with
  | ["reject"] => some .reject
  | ["ok", n] => n.toNat?.map .ok
  | "error" :: msg => some (.error (" ".intercalate msg))
  | "inconclusive" :: why => some (.inconclusive (" ".intercalate why))
  | _ => none

/-! ## The semantics' outcome -/

def errorText : RuntimeErr → String
  | .assertion "" => "Assertion failed"
  | .assertion msg => s!"Assertion failed: {msg}"
  | .error msg => msg
  | .outOfRange .. => "out-of-range value"
  | .indexOutOfRange => "index out of range"
  | .undefinedRead => "read of undefined value"
  | .overflow op => s!"integer overflow in {op}"
  | .divisionByZero => "division by zero"
  | .modulusByZero => "modulus by zero"
  | .forStepZero => "infinite loop due to step being 0"
  | .forStepWrongDirection => "infinite loop due to step being in the wrong direction"
  | .missingReturn => "reached without returning"

def errOutcome : Err → Outcome
  | .runtime e => .error (errorText e)
  | .static _ => .reject
  | .outOfFuel => .inconclusive "out of fuel"
  -- Only where rumur would silently drop the state, e.g. in an invariant.
  | .assumption => .inconclusive "assume outside a rule"

def leanOutcome : CheckResult → Outcome
  | .ok n => .ok n
  | .notHit m => .error s!"cover \"{m}\" not hit"
  | .notLive "" => .error "liveness property violated"
  | .notLive m => .error s!"liveness property \"{m}\" violated"
  | .incomplete n => .inconclusive s!"state bound reached after {n} states"
  | .error f _ =>
    match f with
    | .program e | .startstate _ e | .guard _ e | .action _ e | .invariant _ (some e)
      | .assumption _ e | .property _ e => errOutcome e
    -- rumur numbers unnamed invariants; the semantics does not.
    | .invariant "" none => .error "invariant failed"
    | .invariant name none => .error s!"invariant \"{name}\" failed"
    | .deadlock => .error "deadlock"

/-! ## rumur's outcome -/

def trim (s : String) : String := s.trimAscii.toString

/-- `s` without the prefix `p`, if it has it. -/
def dropPrefix? (s p : String) : Option String :=
  if s.startsWith p then some (s.drop p.length).toString else none

/-- Drop a location `file.m:line.col: ` at the start of a message. -/
def dropLocation (msg : String) : String :=
  match msg.splitOn ".m:" with
  | _ :: rest@(_ :: _) =>
    match (".m:".intercalate rest).splitOn ": " with
    | _ :: m@(_ :: _) => ": ".intercalate m
    | _ => msg
  | _ => msg

/-- The kind of error in one of rumur's messages, without the names of
variables, rules and functions, which the semantics does not report. -/
def errorKind (msg : String) : String :=
  let (assertion, msg) := match dropPrefix? msg "Assertion failed: " with
    | some m => (true, m)
    | none => (false, msg)
  let msg := (dropLocation msg).splitOn " within " |>.head!
  let kinds := ["index out of range", "read of undefined value", "division by zero",
    "modulus by zero", "infinite loop due to step being 0"]
  let msg :=
    if let some k := kinds.find? (msg.startsWith ·) then k
    else if msg.startsWith "integer overflow in " then (msg.splitOn " in expression").head!
    else if (msg.splitOn "out-of-range value").length > 1 then "out-of-range value"
    else if (msg.splitOn "reached without returning").length > 1 then "reached without returning"
    else if let some n := dropPrefix? msg "invariant " then
      if n.front.isDigit then "invariant failed" else msg
    else if let some n := dropPrefix? msg "liveness property " then
      if n.front.isDigit then "liveness property violated" else (msg.dropEndWhile (· == ':')).toString
    else msg
  if assertion then s!"Assertion failed: {msg}" else msg

/-- The outcome reported by a generated checker. -/
def checkerOutcome (code : UInt32) (out : String) : Outcome :=
  let lines := out.splitOn "\n" |>.map trim |>.filter (· != "")
  let after (l : String) := (lines.dropWhile (· != l)).drop 1 |>.head?
  match code with
  | 0 =>
    let n := lines.findSome? fun l =>
      if (l.splitOn " states, ").length > 1 then (l.splitOn " ").head!.toNat? else none
    match n with
    | some n => .ok n
    | none => .inconclusive "no state count in the checker's output"
  | 1 =>
    match after "The following is the error trace for the error:" with
    | some l => .error (errorKind l)
    | none =>
      -- Covers and liveness properties are reported without a trace.
      match lines.find? fun l => l.endsWith " not hit" || l.startsWith "liveness property " with
      | some l => .error (errorKind l)
      | none => .inconclusive "no error in the checker's output"
  | code => .inconclusive s!"the checker exited with {code}"

/-! ## Expectations -/

inductive LeanExpect
  | skip (reason : String)
  | outcome (o : Outcome) (reason : String)

structure Expect where
  /-- rumur's outcome, or why the model is skipped. -/
  rumur : Except String Outcome
  lean : Option LeanExpect := none

/-- A line `text -- reason`. -/
def splitReason (s : String) : String × String :=
  match s.splitOn " -- " with
  | t :: r@(_ :: _) => (trim t, trim (" -- ".intercalate r))
  | _ => (trim s, "")

def parseExpected (contents : String) : Except String (List (String × Expect)) := do
  let mut entries : Array (String × Expect) := #[]
  for line in contents.splitOn "\n" do
    if trim line == "" then continue
    if line.startsWith " " then
      let some (name, e) := entries.back? | throw s!"lean line without a model: {line}"
      let some l := dropPrefix? (trim line) "lean " | throw s!"expected a lean line: {line}"
      let (o, reason) := splitReason l
      let lean ← if o == "skip" then pure (LeanExpect.skip reason) else
        match Outcome.parse o with
        | some o => pure (.outcome o reason)
        | none => throw s!"not an outcome: {o}"
      entries := entries.pop.push (name, { e with lean })
    else
      let name := (line.splitOn " ").head!
      let (o, reason) := splitReason (line.drop name.length).toString
      let rumur ← if o == "skip" then pure (.error reason) else
        match Outcome.parse o with
        | some o => pure (.ok o)
        | none => throw s!"not an outcome: {o}"
      entries := entries.push (name, { rumur })
  return entries.toList

def Expect.render (name : String) (e : Expect) : String :=
  let pad := "".pushn ' ' (24 - min 23 name.length)
  let first := match e.rumur with
    | .ok o => s!"{name}{pad}{o.toString}"
    | .error reason => s!"{name}{pad}skip -- {reason}"
  match e.lean with
  | none => first
  | some (.skip reason) => s!"{first}\n  lean skip -- {reason}"
  | some (.outcome o reason) => s!"{first}\n  lean {o.toString} -- {reason}"

/-! ## Headers -/

def header (contents key : String) : Option String :=
  contents.splitOn "\n" |>.findSome? fun l => (dropPrefix? l s!"-- {key}:").map trim

/-- The quoted strings in a header like `['--flag', 'value']`. Computed flags
like rumur's `smt_args()`, which only help rumur simplify, give none. -/
def quoted (s : String) : List String :=
  go (s.splitOn "'")
where
  go : List String → List String
    | _ :: q :: rest => q :: go rest
    | _ => []

structure Settings where
  cfg : Config := {}
  deadlock : Bool := true

def valueType? : String → Option ValueType
  | "uint8_t" => some .uint8 | "int8_t" => some .int8
  | "uint16_t" => some .uint16 | "int16_t" => some .int16
  | "uint32_t" => some .uint32 | "int32_t" => some .int32
  | _ => none

/-- The settings for rumur's flags, or why they are not supported. -/
def settings (st : Settings) : List String → Except String Settings
  | [] => pure st
  | "--value-type" :: t :: fs => do settings (← withValueType st t) fs
  | "--deadlock-detection" :: "off" :: fs => settings { st with deadlock := false } fs
  | "--deadlock-detection" :: "stuttering" :: fs => settings { st with deadlock := true } fs
  -- Flags that only change how the checker runs.
  | "--threads" :: _ :: fs | "--counterexample-trace" :: _ :: fs | "--sandbox" :: _ :: fs
  | "--pack-state" :: _ :: fs | "--scalarset-schedules" :: _ :: fs => settings st fs
  | "--deadlock-detection" :: m :: _ => throw s!"--deadlock-detection {m} is not supported"
  | f :: fs =>
    match dropPrefix? f "--value-type=" with
    | some t => do settings (← withValueType st t) fs
    | none => throw s!"{f} is not supported"
where
  withValueType (st : Settings) (t : String) : Except String Settings := do
    let some vt := valueType? t | throw s!"--value-type {t} is not supported"
    return { st with cfg.valueType := vt }

/-! ## Running -/

structure Tools where
  rumur : String
  cc : String
  dir : System.FilePath

def run (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd, args }
  return (out.exitCode, out.stdout ++ out.stderr)

def runRumur (tools : Tools) (path : System.FilePath) (flags : List String) : IO Outcome := do
  let base := tools.dir / (path.parent.bind (·.fileName) |>.getD "") / (path.fileStem.getD "model")
  IO.FS.createDirAll (base.parent.getD tools.dir)
  let c := base.addExtension "c"
  let (code, _) ← run tools.rumur
    (#["--threads", "1"] ++ flags.toArray ++ #[path.toString, "--output", c.toString])
  if code != 0 then return .reject
  let (code, _) ← run tools.cc #["-std=c11", "-march=native", "-O3", "-fwhole-program",
    "-mcx16", c.toString, "-o", base.toString, "-lpthread"]
  if code != 0 then return .inconclusive "C compilation failed"
  let (code, out) ← run base.toString #[]
  return checkerOutcome code out

inductive Status
  | pass
  | expected (reason : String)
  | skip (reason : String)
  | fail (reason : String)
  /-- A failure because the `lean` line no longer applies; `--update` drops it. -/
  | stale (reason : String)

structure Result where
  status : Status
  /-- rumur's actual outcome, if it was run. -/
  rumur : Option Outcome := none

def checkLean (f : MurphiFile) (st : Settings) (rumur : Outcome) : Option LeanExpect → Status
  | some (.skip reason) => .skip reason
  | lean =>
    match f.program with
    | .error e => .fail s!"the model cannot be read: {(e.splitOn "\n").head!}"
    | .ok p =>
      let got := leanOutcome (p.check st.cfg st.deadlock)
      match lean with
      | some (.outcome want reason) =>
        if got == rumur then .stale s!"agrees with rumur ({got.toString}), but a lean line says {want.toString}"
        else if got == want then .expected s!"{got.toString} -- {reason}"
        else .fail s!"semantics: {got.toString}; expected {want.toString}"
      | _ =>
        if got == rumur then .pass
        else .fail s!"semantics: {got.toString}; rumur: {rumur.toString}"

def runTest (tools : Tools) (f : MurphiFile) (expect : Option Expect) : IO Result := do
  if let some { rumur := .error reason, .. } := expect then return { status := .skip reason }
  let contents ← IO.FS.readFile f.path
  let flags := quoted ((header contents "rumur_flags").getD "")
  -- The semantics has no symmetry reduction, so with scalarsets it is compared
  -- with rumur without it; with it, rumur must still find the same result.
  let usesScalarset := (contents.toLower.splitOn "scalarset").length > 1
  let got ← runRumur tools f.path (if usesScalarset then flags ++ ["--symmetry-reduction", "off"] else flags)
  if usesScalarset then
    let reduced ← runRumur tools f.path flags
    unless reduced.sameResult got do
      return { status := .fail s!"rumur with symmetry reduction: {reduced.toString}; without: {got.toString}",
               rumur := got }
  let some e := expect | return { status := .fail "no expectation (run with --update)", rumur := got }
  let .ok want := e.rumur | unreachable!
  if got != want then
    return { status := .fail s!"rumur: {got.toString}; expected {want.toString}", rumur := got }
  if let (some (.skip reason), .ok _) := (e.lean, f.program) then
    return { status := .stale s!"a lean line skips it ({reason}), but the model can be read", rumur := got }
  match settings {} flags with
  | .error why => return { status := .skip why, rumur := got }
  | .ok st => return { status := checkLean f st got e.lean, rumur := got }

/-- Apply `f` to all elements, running `jobs` of them at a time. -/
def parMap [Inhabited β] (jobs : Nat) (xs : Array α) (f : α → IO β) : IO (Array β) := do
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate xs.size default)
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some x := xs[i]? | break
      let r ← f x
      results.modify (·.set! i r)
  let tasks ← (List.range jobs).mapM fun _ => IO.asTask worker .dedicated
  for t in tasks do IO.ofExcept (← IO.wait t)
  results.get

instance : Inhabited Result := ⟨{ status := .skip "" }⟩

def jobs : IO Nat := do
  let (code, out) ← run "nproc" #[]
  return if code == 0 then (trim out).toNat?.getD 4 else 4

end Murphi.DiffTest

open Murphi Murphi.DiffTest in
def main (args : List String) : IO UInt32 := do
  let rumur := (← IO.getEnv "RUMUR").getD "rumur/build/rumur/rumur"
  unless ← System.FilePath.pathExists rumur do
    IO.eprintln s!"warning: rumur not found at {rumur} (set RUMUR); skipping the differential tests"
    return 0
  let tools := { rumur, cc := (← IO.getEnv "CC").getD "cc", dir := ".lake/build/difftest" }
  let update := args.contains "--update"
  let filters := args.filter (· != "--update")
  let mut counts := (0, 0, 0, 0)
  for (dir, files) in [("tests/rumur", rumurTests), ("tests/rumur-suite", rumurSuite)] do
    let expectedPath := System.FilePath.mk dir / "expected"
    let expected ← if ← expectedPath.pathExists then
        match parseExpected (← IO.FS.readFile expectedPath) with
        | .ok e => pure e
        | .error e => throw (IO.userError s!"{expectedPath}: {e}")
      else pure []
    let name (f : MurphiFile) := (System.FilePath.mk f.path).fileStem.getD f.path
    let files := if filters.isEmpty then files
      else files.filter fun f => filters.any (f.path.endsWith ·)
    let results ← parMap (← jobs) files.toArray fun f => runTest tools f (expected.lookup (name f))
    for (f, r) in files.zip results.toList do
      let (pass, exp, skip, fail) := counts
      counts ← match r.status with
        | .pass => pure (pass + 1, exp, skip, fail)
        | .expected why => do IO.println s!"DIFF {name f}: {why}"; pure (pass, exp + 1, skip, fail)
        | .skip why => do IO.println s!"SKIP {name f}: {why}"; pure (pass, exp, skip + 1, fail)
        | .fail why | .stale why => do IO.println s!"FAIL {name f}: {why}"; pure (pass, exp, skip, fail + 1)
    if update then
      let actual := files.zip results.toList |>.map fun (f, r) => (name f, r.rumur)
      let stale := files.zip results.toList |>.filterMap fun (f, r) =>
        if r.status matches .stale _ then some (name f) else none
      let entries := (actual.map (·.1) ++ (expected.map (·.1)).filter (!(actual.map (·.1)).contains ·))
      let lines := entries.mergeSort (· ≤ ·) |>.filterMap fun n =>
        let old := expected.lookup n
        match (actual.lookup n).join, old with
        | some o, _ =>
          let lean := if stale.contains n then none else old.bind (·.lean)
          some (Expect.render n { rumur := .ok o, lean })
        | none, some e => some (Expect.render n e)
        | none, none => none
      IO.FS.writeFile expectedPath ("\n".intercalate lines ++ "\n")
      IO.println s!"updated {expectedPath}"
  let (pass, exp, skip, fail) := counts
  IO.println s!"{pass} passed, {exp} expected differences, {skip} skipped, {fail} failed"
  return if fail == 0 then 0 else 1
