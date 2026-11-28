-- rumur_flags: ['--value-type', 'int8_t', '--deadlock-detection', 'off']

-- rumur accepts a literal that does not fit the value type, and wraps it; here
-- it is never evaluated. Such literals are not well-formed.

var
  x: 0 .. 100;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  x := 200 - 100;
end;
