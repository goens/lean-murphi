-- rumur_flags: ['--value-type', 'int8_t', '--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- Local constants are evaluated at compile time like global ones, without
-- overflow checks: C = 200 is -56 in int8_t.

var
  x: -128 .. 127;

startstate
  const C: 100 + 100;
begin
  x := C;
end;

invariant x = -56;
