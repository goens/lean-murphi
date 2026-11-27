-- rumur_exit_code: 1
-- lean_expect: error (no well-formedness pass yet: the redeclaration is accepted)

-- `true` and `false` are declared in the global scope, so a global declaration
-- with the same name is a duplicate.

const true: 0;

var
  x: boolean;

startstate begin
  x := false;
end;
