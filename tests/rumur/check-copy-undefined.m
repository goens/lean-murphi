-- checker_exit_code: 1

-- Copying an undefined scalar is not allowed: `x := y` with `y` undefined is a
-- read of an undefined value.

var
  x : 3..5;
  y : 3..5;

startstate begin
  x := y;
end;

rule begin end;
