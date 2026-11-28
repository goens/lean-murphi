import Murphi.Frontend

open Murphi Frontend

def usage : String :=
  "usage: lake exe murphi [--value-type TYPE] [--deadlock-detection off|stuttering] \
  [--max-states N] FILE.m"

unsafe def mainUnsafe (args : List String) : IO UInt32 := do
  let file :: flags := args.reverse | IO.eprintln usage; return 1
  if file == "--help" then IO.println usage; return 0
  match settings {} flags.reverse with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 1
  | .ok st =>
    match ← loadProgram file with
    | .error e => IO.eprintln e; return 1
    | .ok p =>
      let (out, code) := check p st
      IO.println out
      return code

def main (args : List String) : IO UInt32 := unsafe mainUnsafe args
