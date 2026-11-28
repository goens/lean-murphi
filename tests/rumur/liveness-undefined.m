-- checker_exit_code: 1
-- checker_output: re.compile(r'read of undefined value')

-- Evaluating a liveness property is an error when it reads an undefined value.

var
  x: boolean;
  y: boolean;

startstate begin
  x := false;
end;

rule begin
  x := !x;
end;

liveness "y" y;
