-- rumur_exit_code: 1

-- A constant cannot be assigned to, even where the assignment never runs.

const N: 1;

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  N := 0;
end;
