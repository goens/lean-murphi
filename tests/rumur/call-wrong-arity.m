-- rumur_exit_code: 1

-- A call with the wrong number of arguments is an error, even where it never
-- runs.

var
  x: boolean;

procedure p(b: boolean); begin
  x := b;
end;

startstate begin
  x := false;
end;

rule x ==> begin
  p(true, false);
end;
