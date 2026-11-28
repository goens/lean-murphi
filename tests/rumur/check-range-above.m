-- checker_exit_code: 1

-- Assigning one more than the upper bound of a range is a runtime error.

var
  x : 3..5;
  y : 0..9;

startstate begin
  y := 6;
  x := y;
end;

rule begin end;
