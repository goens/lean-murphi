-- rumur_flags: ['--deadlock-detection', 'off']

-- Like int-auto-uint8-underflow.m, but the range -1..3 contains a negative
-- number, so rumur picks int8_t and `x - 1` with x = 0 is fine.

var
  x: -1 .. 3;
  y: boolean;

startstate begin
  x := 0;
  y := true;
end;

rule begin
  y := x - 1 < 0;
end;
