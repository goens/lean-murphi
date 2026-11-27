-- checker_output: re.compile(r'\b1 states\b')

-- A state that fails a top-level assumption is dropped, but the rule leading to
-- it still counts against a deadlock: there is one state and no deadlock.

var
  x: boolean;

startstate begin
  x := false;
end;

rule begin
  x := !x;
end;

assume x = false;
