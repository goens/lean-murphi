-- rumur_flags: ['--deadlock-detection', 'off']

-- The constants of an enumeration in a parameter type are declared in the
-- procedure, so its body can use them.

var
  x: boolean;

procedure p(c: enum { A, B }); begin
  x := c = A;
end;

startstate begin
  x := false;
end;

rule
  var y: enum { A, B };
begin
  y := A;
  p(y);
end;
