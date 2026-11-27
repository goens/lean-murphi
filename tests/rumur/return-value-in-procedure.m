-- rumur_exit_code: 1

-- A procedure has no result, so `return e` in a procedure is rejected.

var
  x: boolean;

procedure p(); begin
  return true;
end;

startstate begin
  x := true;
end;
