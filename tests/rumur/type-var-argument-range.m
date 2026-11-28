-- rumur_exit_code: 1

-- A var argument of a range type must have the same bounds as the parameter,
-- even where the call never runs.

var
  x: 0 .. 1;
  y: 0 .. 2;

procedure p(var z: 0 .. 1); begin
  z := 0;
end;

startstate begin
  x := 0;
  y := 0;
end;

rule x = 1 ==> begin
  p(y);
end;
