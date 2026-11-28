import Murphi.Syntax.Import
import Murphi.Syntax.Typeclasses

/-!
# Round trip of the EDSL and the pretty printer

Every model that the EDSL reads must read back as the same program from its
printed form, so that printing it again gives the same text.
-/

open Lean Elab Command Term

namespace Murphi.Roundtrip

unsafe def read (src fileName : String) : CommandElabM (Except String Program) := do
  match Parser.runParserCategory (← getEnv) `program src fileName with
  | .error e => return .error e
  | .ok stx =>
    try
      liftTermElabM <| Term.withoutErrToSorry do
        return .ok (← evalTerm Program (mkConst ``Program) (← `([murϕ_program| $(⟨stx⟩)])))
    catch e => return .error (← e.toMessageData.toString)

/-- `murphi_roundtrip "dir"` checks the round trip for the `.m` files in `dir`
that the EDSL reads, relative to the current file. -/
syntax (name := murphiRoundtrip) "murphi_roundtrip " str : command

@[command_elab murphiRoundtrip] unsafe def elabMurphiRoundtrip : CommandElab
  | `(murphi_roundtrip $path) => do
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "." / path.getString
    let files := (← dir.readDir).filter (·.path.extension == some "m") |>.map (·.path)
    for file in files.qsort (·.toString < ·.toString) do
      let .ok p ← read (preprocess (← IO.FS.readFile file)) file.toString | continue
      let name := file.fileStem.getD file.toString
      match ← read (toString p) s!"{name} (printed)" with
      | .error e => logError m!"{name}: the printed program does not read back: {e}"
      | .ok p' =>
        unless decide (p = p') do
          logError m!"{name}: the printed program reads back as a different one:\n{p'}"
  | _ => throwUnsupportedSyntax

murphi_roundtrip "../tests/rumur"
murphi_roundtrip "../tests/rumur-suite"

end Murphi.Roundtrip
