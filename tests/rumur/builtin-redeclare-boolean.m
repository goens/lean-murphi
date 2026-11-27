-- rumur_exit_code: 1
-- lean_expect: error (no well-formedness pass yet: the redeclaration is accepted)

-- `boolean` is a keyword, so it cannot be declared, not even locally.

var
  x: boolean;

procedure p(); type boolean: 0 .. 1; begin end;

startstate begin
  x := false;
end;
