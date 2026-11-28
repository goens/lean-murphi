-- rumur_exit_code: 1

-- An unknown name is an error, even where it is never evaluated.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  x := y;
end;
