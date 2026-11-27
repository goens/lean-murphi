-- rumur_flags: ['--value-type', 'int8_t']
-- lean_expect: reject (a literal that does not fit is a static error)
-- checker_exit_code: 1
-- checker_output: re.compile(r'integer overflow in subtraction')

-- A literal that does not fit the value type wraps: 200 becomes -56 in int8_t,
-- and -56 - 100 overflows, although 200 - 100 would fit.

var
  x: 0 .. 100;

startstate begin
  x := 200 - 100;
end;
