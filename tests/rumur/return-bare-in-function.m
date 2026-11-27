-- rumur_exit_code: 1

-- A function must return a value, so a bare `return` in a function is
-- rejected.

var
  x: boolean;

function f(): boolean; begin
  return;
end;

startstate begin
  x := f();
end;
