-- rumur_exit_code: 1
-- lean_expect: error (no well-formedness pass yet: the return is never executed)

-- A procedure has no result, so `return e` in a procedure is rejected.

var
  x: boolean;

procedure p(); begin
  return true;
end;

startstate begin
  x := true;
end;
