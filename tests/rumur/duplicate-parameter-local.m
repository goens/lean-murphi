-- rumur_exit_code: 1

-- Parameters and local declarations of a procedure are in the same scope, so a
-- local with the name of a parameter is a duplicate.

var
  x: boolean;

procedure p(b: boolean); var b: boolean; begin
  x := b;
end;

startstate begin
  x := false;
end;
