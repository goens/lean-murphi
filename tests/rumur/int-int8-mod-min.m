-- rumur_flags: ['--value-type', 'int8_t', '--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b2 states\b')

-- Unlike division, -128 % -1 is not an error: rumur defines it as 0. The states
-- are x = -128 and x = 0.

var
  x: -128 .. 127;

startstate begin
  x := -128;
end;

rule begin
  x := x % -1;
end;
