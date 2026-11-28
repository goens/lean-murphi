-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b2 states\b')

-- Passing an undefined variable as a value argument is not a read: neither the
-- procedure nor the function reads its parameter, so there is no error.

var
  x: 0 .. 1;
  y: 0 .. 1;

procedure p(v: 0 .. 1);
begin
  x := 1;
end;

function f(v: 0 .. 1; w: 0 .. 1): 0 .. 1;
begin
  return 1;
end;

rule "call" x = 0 ==> begin
  p(y);
  x := f(y, y);
end;

startstate begin
  x := 0;
end;
