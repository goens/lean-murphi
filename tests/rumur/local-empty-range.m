-- rumur_exit_code: 1

-- A range whose upper bound is below the lower one is an error, also in a
-- local declaration of a rule that never runs.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> var y: 3 .. 1; begin
  x := 0;
end;
