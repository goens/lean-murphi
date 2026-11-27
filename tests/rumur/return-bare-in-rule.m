-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b2 states\b')

-- A bare `return` ends a rule early: the second assignment never runs, so only
-- x = 0 and x = 1 are reachable.

var
  x: 0 .. 2;

startstate begin
  x := 0;
end;

rule begin
  x := 1;
  return;
  x := 2;
end;
