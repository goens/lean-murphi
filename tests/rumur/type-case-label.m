-- rumur_exit_code: 1

-- The labels of a switch must be comparable to its expression, even in a case
-- that is never taken.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule begin
  switch x
  case 0: x := 1;
  case true: x := 0;
  end;
end;
