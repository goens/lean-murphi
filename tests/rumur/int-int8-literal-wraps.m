-- rumur_flags: ['--value-type', 'int8_t']
-- lean_expect: reject (a literal that does not fit is a static error)
-- checker_exit_code: 1
-- checker_output: re.compile(r'write of out-of-range value')

-- A number that does not fit an explicitly chosen value type is not rejected:
-- the bound 200 wraps around in int8_t, the range 0..200 becomes empty, and
-- writing 0 fails. The semantics should reject such models statically instead.

var
  x: 0 .. 200;

startstate begin
  x := 0;
end;
