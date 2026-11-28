-- rumur_exit_code: 1

-- An assignment from an incompatible type is an error, even where it never
-- runs.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  x := true;
end;
