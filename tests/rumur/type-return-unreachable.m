-- rumur_exit_code: 1

-- A function must return values of its declared type, even when it is never
-- called.

var
  x: 0 .. 1;

function f(): 0 .. 1; begin
  return true;
end;

startstate begin
  x := 0;
end;
