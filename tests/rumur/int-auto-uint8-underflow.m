-- checker_exit_code: 1
-- lean_expect: error (--value-type auto is not mirrored: no overflow in int64)
-- checker_output: re.compile(r'integer overflow in subtraction')

-- With the default `--value-type auto`, rumur picks the narrowest type holding
-- all numbers in the model. Here they are all in 0..3, so it picks uint8_t, and
-- `x - 1` with x = 0 overflows even though the result is only compared.

var
  x: 0 .. 3;
  y: boolean;

startstate begin
  x := 0;
  y := true;
end;

rule begin
  y := x - 1 < 0;
end;
