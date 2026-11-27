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

/-- rumur's keywords, which it matches in any case, as it does `true` and
`false` (`librumur/src/lexer.l`). -/
private def keywords : List String :=
  ["alias", "array", "assert", "assume", "begin", "boolean", "by", "case", "choose", "clear",
   "const", "cover", "do", "else", "elsif", "end", "endalias", "endchoose", "endexists",
   "endfor", "endforall", "endfunction", "endif", "endprocedure", "endrecord", "endrule",
   "endruleset", "endstartstate", "endswitch", "endwhile", "enum", "error", "exists", "for",
   "forall", "function", "if", "invariant", "ismember", "isundefined", "liveness", "multiset",
   "multisetadd", "multisetcount", "multisetremove", "multisetremovepred", "of", "procedure",
   "put", "real", "record", "return", "rule", "ruleset", "scalarset", "startstate", "switch",
   "then", "to", "type", "undefine", "undefined", "union", "var", "while", "false", "true"]

/-- Prepare the contents of a Murphi file for the EDSL, which reads it with
Lean's lexer: C-style comments are blanked out and keywords are written in
lowercase. Strings and `--` comments are left as they are, and lengths and
newlines are kept, so that positions in errors are those of the file. An
unterminated C-style comment is kept, for the parser to reject. -/
def preprocess (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let at? (i : Nat) (c : Char) := cs[i]? == some c
  let mut out := ""
  let mut i := 0
  while h : i < cs.size do
    let c := cs[i]
    if c == '-' && at? (i + 1) '-' then
      while i < cs.size && !at? i '\n' do
        out := out.push cs[i]!
        i := i + 1
    else if c == '/' && at? (i + 1) '*' then
      let mut j := i + 2
      while j < cs.size && !(at? j '*' && at? (j + 1) '/') do
        j := j + 1
      if j < cs.size then
        for k in [i:j + 2] do
          out := out.push (if at? k '\n' then '\n' else ' ')
        i := j + 2
      else
        out := out ++ "/*"
        i := i + 2
    else if c == '"' then
      out := out.push c
      i := i + 1
      while i < cs.size && !at? i '"' do
        if at? i '\\' && i + 1 < cs.size then
          out := out.push '\\'
          i := i + 1
        out := out.push cs[i]!
        i := i + 1
      if i < cs.size then
        out := out.push '"'
        i := i + 1
    else if c.isAlphanum || c == '_' then
      let start := i
      while i < cs.size && (cs[i]!.isAlphanum || at? i '_') do
        i := i + 1
      let word := String.ofList (cs.extract start i).toList
      out := out ++ (if keywords.contains word.toLower then word.toLower else word)
    else
      out := out.push c
      i := i + 1
  return out

private def parseMurphiFile? (file : System.FilePath) :
    CommandElabM (Except String (TSyntax `program)) := do
  let contents := preprocess (← IO.FS.readFile file)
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
