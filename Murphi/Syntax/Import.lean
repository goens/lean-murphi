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

/-- `murphi_file p "file.m"` defines `p : Program` as the Murphi program in
`file.m`, parsed with the EDSL. The path is relative to the current file, as
for `include_str`. -/
syntax (name := murphiFile) "murphi_file " ident str : command

@[command_elab murphiFile] def elabMurphiFile : CommandElab
  | `(murphi_file $name $path) => do
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let file := dir / path.getString
    let contents ← IO.FS.readFile file
    let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `program contents file.toString
    let stx := setInfo (.fromRef (← getRef)) stx
    elabCommand (← `(def $name : Program := [murϕ_program| $(⟨stx⟩)]))
  | _ => throwUnsupportedSyntax

end Murphi
