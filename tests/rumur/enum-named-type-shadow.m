-- rumur_flags: ['--deadlock-detection', 'off']

-- Only an enumeration written in a declaration declares its constants: a
-- variable of the named type `color` does not declare `red` again, so `red`
-- stays the local variable.

type
  color: enum { red, green };

var
  x: boolean;

startstate
  var red: boolean;
  var c: color;
begin
  red := true;
  c := green;
  x := red;
end;

invariant x;
