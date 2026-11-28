import Murphi.Syntax.Import
import Murphi.Check.Explore

/-!
# Frontend

Reading a Murphi file at run time, with the `murphi_file` command, and checking
it with rumur's flags and a report in the style of rumur's checker. Used by the
executable (`lake exe murphi`) and the differential tests.
-/

open Lean Elab

namespace Murphi

/-! ## Messages, as rumur's checker words them -/

def RuntimeErr.text : RuntimeErr → String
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

def Err.text : Err → String
  | .runtime e => e.text
  | .static msg => msg
  | .outOfFuel => "out of fuel"
  | .assumption => "assume outside a rule"

-- `rule` is a keyword of the EDSL, so rules are named `r`.
def Failure.text : Failure → String
  | .program e => e.text
  | .startstate name e => s!"{e.text} within startstate {name.quote}"
  | .invariant "" none => "invariant failed"
  | .invariant name none => s!"invariant {name.quote} failed"
  | .invariant name (some e) => s!"{e.text} within invariant {name.quote}"
  | .guard r e => s!"{e.text} within the guard of rule {r.quote}"
  | .action r e => s!"{e.text} within rule {r.quote}"
  | .assumption name e => s!"{e.text} within assumption {name.quote}"
  | .property name e => s!"{e.text} within property {name.quote}"
  | .deadlock => "deadlock"

/-- Scalarset values are numbered from 1, as rumur prints them. -/
partial def Value.text : Value → String
  | .undef => "Undefined"
  | .bool b => toString b
  | .int n => toString n
  | .enum c => c
  | .scalar i => toString (i + 1)
  | .record fs => "{" ++ ", ".intercalate (fs.map fun (f, v) => s!"{f}: {v.text}") ++ "}"
  | .array es => "[" ++ ", ".intercalate (es.map fun (i, v) => s!"{i.text}: {v.text}") ++ "]"

namespace Frontend

/-! ## rumur's flags -/

structure Settings where
  cfg : Config := {}
  deadlock : Bool := true
  maxStates : Nat := 10000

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
  | "--max-states" :: n :: fs => do
    let some n := n.toNat? | throw s!"--max-states {n} is not a number"
    settings { st with maxStates := n } fs
  -- Flags that only change how the checker runs.
  | "--threads" :: _ :: fs | "--counterexample-trace" :: _ :: fs | "--sandbox" :: _ :: fs
  | "--pack-state" :: _ :: fs | "--scalarset-schedules" :: _ :: fs => settings st fs
  | "--deadlock-detection" :: m :: _ => throw s!"--deadlock-detection {m} is not supported"
  | f :: fs =>
    if f.startsWith "--value-type=" then do
      settings (← withValueType st (f.drop "--value-type=".length).toString) fs
    else throw s!"{f} is not supported"
where
  withValueType (st : Settings) (t : String) : Except String Settings := do
    let some vt := valueType? t | throw s!"--value-type {t} is not supported"
    return { st with cfg.valueType := vt }

/-! ## Reading a file -/

/-- Elaborate `murphi_file murphiProgram "file.m"` in `env`, as if in a file
next to `path`, and evaluate the program it defines. -/
unsafe def elabProgram (env : Environment) (path : System.FilePath) : IO (Except String Program) := do
  let ctx : Command.Context :=
    { fileName := path.toString, fileMap := default, snap? := none, cancelTk? := none }
  let cmd : Command.CommandElabM Unit := do
    let file := Syntax.mkStrLit (path.fileName.getD path.toString)
    Command.elabCommand (← `(murphi_file $(mkIdent `murphiProgram) $file))
  match ← (cmd ctx |>.run (Command.mkState env)).toBaseIO with
  | .error e => return .error (← e.toMessageData.toString)
  | .ok ((), st) =>
    if st.messages.hasErrors then
      let msgs ← st.messages.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
      return .error ("\n".intercalate msgs)
    return st.env.evalConst Program {} `murphiProgram (checkMeta := false)

/-- Read a Murphi file as `murphi_file` does. The modules of this package are
found through `LEAN_PATH`, which `lake exe` sets, also in packages that depend
on this one. -/
unsafe def loadProgram (path : System.FilePath) : IO (Except String Program) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Murphi.Syntax.Import }] {} (loadExts := true)
  elabProgram env path

/-! ## Reports -/

/-- The report of a check, and the exit code of rumur's checker for it. -/
def report (globals : List (ID × Ty)) : CheckResult → String × UInt32
  | .ok n => (s!"No error found.\n\n{n} states", 0)
  | .notHit m => (s!"cover {m.quote} not hit", 1)
  | .notLive "" => ("liveness property violated", 1)
  | .notLive m => (s!"liveness property {m.quote} violated", 1)
  | .incomplete n => (s!"Exploration stopped after {n} states (--max-states)", 2)
  | .error f state =>
    let vars := match state with
      | some s => (globals.zip s.toList).map fun ((x, _), v) => s!"{x}:{v.text}"
      | none => []
    ("\n".intercalate <|
      ["The following is the error trace for the error:", "", s!"\t{f.text}", ""] ++
      (if vars.isEmpty then [] else vars ++ ["End of the error trace."]), 1)

/-- Check a program as `Program.check` does, with a report. -/
def check (p : Program) (st : Settings) : String × UInt32 :=
  match p.checkWellFormed st.cfg with
  | .error why => (s!"error: {why}", 1)
  | .ok () =>
    match p.denote st.cfg with
    | .error e => (s!"error: {e.text}", 1)
    | .ok M => report M.globals (M.explore st.deadlock st.maxStates)

end Frontend

end Murphi
