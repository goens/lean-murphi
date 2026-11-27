-- checker_exit_code: 1
-- checker_output: re.compile(r'read of undefined value')

-- An error while evaluating a top-level assumption is an error.

var
  x: boolean;
  y: boolean;

startstate begin
  x := false;
end;

rule begin
  x := !x;
end;

assume y;
