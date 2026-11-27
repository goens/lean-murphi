import Murphi.Syntax.EDSL

open Lean Elab Command

namespace Murphi

/-- Replace all source positions, so that syntax parsed from another file
reports errors at the command that read it. -/
private partial def setInfo (info : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node info k (args.map (setInfo info))
  | .atom _ v => .atom info v
  | .ident _ raw v pre => .ident info raw v pre
  | .missing => .missing

/-- A path given relative to the current file, as for `include_str`. -/
private def relativePath (path : String) : CommandElabM System.FilePath := do
  return (System.FilePath.mk (← getFileName)).parent.getD "." / path

private def parseMurphiFile? (file : System.FilePath) :
    CommandElabM (Except String (TSyntax `program)) := do
  let contents ← IO.FS.readFile file
  let info := SourceInfo.fromRef (← getRef)
  return (Parser.runParserCategory (← getEnv) `program contents file.toString).map
    fun stx => ⟨setInfo info stx⟩

private def parseMurphiFile (file : System.FilePath) : CommandElabM (TSyntax `program) := do
  ofExcept (← parseMurphiFile? file)

/-- `murphi_file p "file.m"` defines `p : Program` as the Murphi program in
`file.m`, parsed with the EDSL. The path is relative to the current file, as
for `include_str`. -/
syntax (name := murphiFile) "murphi_file " ident str : command

@[command_elab murphiFile] def elabMurphiFile : CommandElab
  | `(murphi_file $name $path) => do
    let stx ← parseMurphiFile (← relativePath path.getString)
    elabCommand (← `(def $name : Program := [murϕ_program| $stx]))
  | _ => throwUnsupportedSyntax

/-- A Murphi file read with `murphi_dir`. -/
structure MurphiFile where
  /-- The path of the file, relative to the working directory of the build. -/
  path : String
  /-- The program, or the parse error. -/
  program : Except String Program

/-- `murphi_dir ps "dir"` defines `ps : List MurphiFile` from the `.m` files in
`dir`, sorted by name. The path is relative to the current file, as for
`include_str`. A file that does not parse is recorded with its error. -/
syntax (name := murphiDir) "murphi_dir " ident str : command

@[command_elab murphiDir] def elabMurphiDir : CommandElab
  | `(murphi_dir $name $path) => do
    let dir ← relativePath path.getString
    let files := (← dir.readDir).filter (·.path.extension == some "m") |>.map (·.path)
    let files := files.qsort (·.toString < ·.toString)
    let entries ← files.mapM fun file => do
      let program ← match ← parseMurphiFile? file with
        | .ok stx => do
          let term ← `([murϕ_program| $stx])
          -- Some syntax parses without having a translation; that is recorded
          -- as an error instead of failing the whole command.
          let elab? ← liftTermElabM <| Term.withoutErrToSorry do
            try
              discard <| Term.elabTermEnsuringType term (mkConst ``Program)
              Term.synthesizeSyntheticMVarsNoPostponing
              return none
            catch e => return some (← e.toMessageData.toString)
          match elab? with
          | none => `(.ok $term)
          | some e => `(.error $(quote e))
        | .error e => `(.error $(quote e))
      `({ path := $(quote file.toString), program := $program })
    elabCommand (← `(def $name : List MurphiFile := [$entries,*]))
  | _ => throwUnsupportedSyntax

end Murphi
