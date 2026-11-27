import MurphiTest.Programs
import MurphiTest.Domain
import MurphiTest.EDSL
import MurphiTest.Semantics
import Murphi.Check.Explore

/-!
# Differential testing against rumur

`lake test` runs every model in `tests/rumur` through rumur and through the
semantics (`Program.check`), and compares the outcomes: both reject the model,
both find no error in the same number of states, or both find the same kind of
error.

Headers in the models, besides those of `run.sh`:
* `-- lean_expect: <reject|ok|error> <reason>` marks an expected difference:
  the semantics' outcome is of the given kind and differs from rumur's.

The rumur binary and the C compiler are taken from `RUMUR` and `CC`, as in
`run.sh`. Arguments restrict the run to the models whose path ends in one of them.
-/

namespace Murphi.DiffTest

/-- The outcome of checking a model, as far as it is compared with rumur. -/
inductive Outcome
  /-- Rejected before exploration: an ill-formed model, or outside the fragment. -/
  | reject
  | ok (states : Nat)
  /-- An error in the model; rumur's output must contain the string. -/
  | error (rumurText : String)
  /-- No result: a bound of the semantics or of the explorer was reached. -/
  | inconclusive (why : String)
  deriving Repr

def Outcome.kind : Outcome → String
  | .reject => "reject"
  | .ok _ => "ok"
  | .error _ => "error"
  | .inconclusive _ => "inconclusive"

def Outcome.toString : Outcome → String
  | .reject => "rejected"
  | .ok n => s!"ok, {n} states"
  | .error t => s!"error \"{t}\""
  | .inconclusive why => s!"inconclusive ({why})"

/-- What rumur prints for an error of this kind. -/
def rumurText : RuntimeErr → String
  | .assertion _ => "Assertion failed"
  | .error msg => msg
  | .outOfRange .. => "out-of-range value"
  | .indexOutOfRange => "index out of range"
  | .undefinedRead => "read of undefined value"
  | .overflow op => s!"integer overflow in {op}"
  | .divisionByZero => "division by zero"
  | .modulusByZero => "modulus by zero"
  | .forStepZero => "infinite loop due to step being 0"
  | .missingReturn => "reached without returning"

def errOutcome : Err → Outcome
  | .runtime e => .error (rumurText e)
  | .static _ => .reject
  | .outOfFuel => .inconclusive "out of fuel"

def leanOutcome : CheckResult → Outcome
  | .ok n => .ok n
  | .incomplete n => .inconclusive s!"state bound reached after {n} states"
  | .error f _ =>
    match f with
    | .program e | .startstate _ e | .guard _ e | .action _ e | .invariant _ (some e) => errOutcome e
    | .invariant name none => .error s!"invariant \"{name}\" failed"
    | .deadlock => .error "deadlock"

/-- How rumur and its generated checker ended. -/
structure RumurRun where
  rumurExit : UInt32
  /-- The checker's exit code and output, if rumur and the C compiler succeeded. -/
  checker : Option (UInt32 × String)
  log : String

def contains (s t : String) : Bool := (s.splitOn t).length > 1

def RumurRun.agrees (r : RumurRun) : Outcome → Bool
  | .reject => r.rumurExit != 0
  | .ok n => match r.checker with
    | some (0, out) => contains (out.replace "\t" " ") s!" {n} states"
    | _ => false
  | .error t => match r.checker with
    | some (1, out) => contains out t
    | _ => false
  | .inconclusive _ => false

def RumurRun.toString (r : RumurRun) : String :=
  match r.checker with
  | none => if r.rumurExit != 0 then "rumur rejects the model" else "C compilation failed"
  | some (code, out) =>
    let lines := out.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· != "")
    s!"checker exited with {code}: " ++ " / ".intercalate (lines.drop (lines.length - 3))

/-! ## Headers -/

def header (contents key : String) : Option String :=
  contents.splitOn "\n" |>.findSome? fun l =>
    let p := s!"-- {key}:"
    if l.startsWith p then some (l.drop p.length).trimAscii.toString else none

/-- The quoted strings in a header like `['--flag', 'value']`. -/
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
  | "uint64_t" => some .uint64 | "int64_t" => some .int64
  | _ => none

/-- The settings for rumur's flags, or why they are not supported. -/
def settings (st : Settings) : List String → Except String Settings
  | [] => pure st
  | "--value-type" :: t :: fs => do
    let some vt := valueType? t | throw s!"--value-type {t} is not supported"
    settings { st with cfg.valueType := vt } fs
  | "--deadlock-detection" :: "off" :: fs => settings { st with deadlock := false } fs
  | "--deadlock-detection" :: "stuttering" :: fs => settings { st with deadlock := true } fs
  | f :: _ => throw s!"{f} is not supported"

/-! ## Running -/

structure Tools where
  rumur : String
  cc : String
  dir : System.FilePath

def run (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd, args }
  return (out.exitCode, out.stdout ++ out.stderr)

def runRumur (tools : Tools) (path : String) (flags : List String) : IO RumurRun := do
  let base := tools.dir / ((System.FilePath.mk path).fileStem.getD "model")
  let c := base.addExtension "c"
  let (rumurExit, log) ← run tools.rumur (flags.toArray ++ #[path, "--output", c.toString])
  if rumurExit != 0 then return { rumurExit, checker := none, log }
  let (ccExit, log) ← run tools.cc #["-std=c11", "-march=native", "-O3", "-fwhole-program",
    "-mcx16", c.toString, "-o", base.toString, "-lpthread"]
  if ccExit != 0 then return { rumurExit, checker := none, log }
  let (code, out) ← run base.toString #[]
  return { rumurExit, checker := some (code, out), log := out }

inductive Status
  | pass
  | expected (reason : String)
  | skip (reason : String)
  | fail (reason : String)

def runTest (tools : Tools) (f : MurphiFile) : IO Status := do
  let contents ← IO.FS.readFile f.path
  let flags := quoted ((header contents "rumur_flags").getD "")
  match settings {} flags with
  | .error why => return .skip why
  | .ok st =>
    let lean := leanOutcome (f.program.check st.cfg st.deadlock)
    let r ← runRumur tools f.path flags
    let agrees := r.agrees lean
    let differs := s!"semantics: {lean.toString}; rumur: {r.toString}"
    match header contents "lean_expect" with
    | none => return if agrees then .pass else .fail differs
    | some e =>
      let kind := (e.splitOn " ").head!
      if agrees then return .fail s!"agrees with rumur, but lean_expect says {e}"
      else if lean.kind == kind then return .expected e
      else return .fail s!"lean_expect says {e}, but {differs}"

end Murphi.DiffTest

open Murphi Murphi.DiffTest in
def main (args : List String) : IO UInt32 := do
  let rumur := (← IO.getEnv "RUMUR").getD "rumur/build/rumur/rumur"
  unless ← System.FilePath.pathExists rumur do
    IO.eprintln s!"warning: rumur not found at {rumur} (set RUMUR); skipping the differential tests"
    return 0
  let tools := { rumur, cc := (← IO.getEnv "CC").getD "cc", dir := ".lake/build/difftest" }
  IO.FS.createDirAll tools.dir
  let tests := if args.isEmpty then rumurTests
    else rumurTests.filter fun f => args.any (f.path.endsWith ·)
  let mut (pass, expected, skip, fail) := (0, 0, 0, 0)
  for f in tests do
    let name := (System.FilePath.mk f.path).fileStem.getD f.path
    match ← runTest tools f with
    | .pass => IO.println s!"PASS {name}"; pass := pass + 1
    | .expected why => IO.println s!"DIFF {name} (expected: {why})"; expected := expected + 1
    | .skip why => IO.println s!"SKIP {name}: {why}"; skip := skip + 1
    | .fail why => IO.println s!"FAIL {name}: {why}"; fail := fail + 1
  IO.println s!"{pass} passed, {expected} expected differences, {skip} skipped, {fail} failed"
  return if fail == 0 then 0 else 1
