-- rumur_flags: ['--value-type', 'int8_t', '--deadlock-detection', 'off']
-- lean_expect: error (constant declarations are checked for overflow)
-- checker_output: re.compile(r'\b1 states\b')

-- Constant declarations are evaluated at compile time without overflow checks,
-- and the result wraps silently: C = 200 is -56 in int8_t.

const
  C: 100 + 100;

var
  x: -128 .. 127;

startstate begin
  x := C;
end;

invariant x = -56;
