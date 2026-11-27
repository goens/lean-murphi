-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- Without a step, a loop whose upper bound is below its lower bound counts
-- down: rumur's default step is then -1. Counting down from 2 to 0 gives
-- ((0 * 3 + 2) * 3 + 1) * 3 + 0 = 21. The bound is not a constant here, as
-- rumur rejects constant bounds going down without a step statically.

var
  n: 0 .. 2;
  x: 0 .. 30;

startstate begin
  n := 2;
  x := 0;
  for i := n to 0 do
    x := x * 3 + i;
  end;
  assert x = 21;
end;

rule begin
end;
