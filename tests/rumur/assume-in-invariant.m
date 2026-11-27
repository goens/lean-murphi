-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b2 states\b')

-- An assume reached while evaluating an invariant, through two functions:
-- rumur drops the state x = 2 (so x = 3 is never reached), where the semantics
-- would report an error. The semantics rejects the model instead.

var
  x: 0 .. 3;

function within(n: 0 .. 3): boolean; begin
  assume n != 2;
  return true;
end;

function ok(n: 0 .. 3): boolean; begin
  return within(n);
end;

startstate begin
  x := 0;
end;

rule x < 3 ==> begin
  x := x + 1;
end;

invariant ok(x);
