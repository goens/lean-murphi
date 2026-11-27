-- rumur_flags: ['--value-type', 'int8_t']
-- checker_exit_code: 1
-- checker_output: re.compile(r'integer overflow in addition')

-- Expressions made only of literals are not folded at compile time: they are
-- evaluated like any other expression, so 100 + 100 overflows int8_t at runtime.

var
  x: 0 .. 100;

startstate begin
  x := (100 + 100) / 2;
end;
