-- rumur_exit_code: 1

-- A condition must be a boolean, even where it is never evaluated.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  if x then
    x := 0;
  end;
end;
