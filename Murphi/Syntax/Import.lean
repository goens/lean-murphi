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

private def parseMurphiFile (file : System.FilePath) : CommandElabM (TSyntax `program) := do
  let contents ← IO.FS.readFile file
  let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `program contents file.toString
  return ⟨setInfo (.fromRef (← getRef)) stx⟩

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
  program : Program

/-- `murphi_dir ps "dir"` defines `ps : List MurphiFile` from the `.m` files in
`dir`, sorted by name. The path is relative to the current file, as for
`include_str`. -/
syntax (name := murphiDir) "murphi_dir " ident str : command

@[command_elab murphiDir] def elabMurphiDir : CommandElab
  | `(murphi_dir $name $path) => do
    let dir ← relativePath path.getString
    let files := (← dir.readDir).filter (·.path.extension == some "m") |>.map (·.path)
    let files := files.qsort (·.toString < ·.toString)
    let entries ← files.mapM fun file => do
      `({ path := $(quote file.toString), program := [murϕ_program| $(← parseMurphiFile file)] })
    elabCommand (← `(def $name : List MurphiFile := [$entries,*]))
  | _ => throwUnsupportedSyntax

end Murphi
