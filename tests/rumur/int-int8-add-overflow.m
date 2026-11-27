-- rumur_flags: ['--value-type', 'int8_t']
-- checker_exit_code: 1
-- checker_output: re.compile(r'integer overflow in addition')

-- Intermediate results must fit the value type too: x + x = 200 overflows
-- int8_t, although the final result 100 would fit.

var
  x: 0 .. 100;

startstate begin
  x := 100;
end;

rule begin
  x := (x + x) / 2;
end;
