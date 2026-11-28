-- checker_exit_code: 1

-- Assigning to an array element checks the value against the element type.

var
  a : array [0..1] of 3..5;
  y : 0..9;

startstate begin
  y := 6;
  a[0] := y;
end;

rule begin end;
