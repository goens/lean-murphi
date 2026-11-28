-- rumur_flags: ['--deadlock-detection', 'off']

-- Both bounds of a range are included: assigning the lower and the upper bound
-- is allowed.

var
  lower : 3..5;
  upper : 3..5;
  y : 0..9;

startstate begin
  y := 3;
  lower := y;
  y := 5;
  upper := y;
end;

rule begin end;

invariant "lower bound" lower = 3;
invariant "upper bound" upper = 5;
