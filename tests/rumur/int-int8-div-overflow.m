-- rumur_flags: ['--value-type', 'int8_t']
-- checker_exit_code: 1
-- checker_output: re.compile(r'integer overflow in division')

-- -128 / -1 = 128 does not fit int8_t.

var
  x: -128 .. 127;

startstate begin
  x := -128;
end;

rule begin
  x := x / -1;
end;
