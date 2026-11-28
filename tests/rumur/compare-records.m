-- rumur_flags: ['--deadlock-detection', 'off']

-- rumur compares records (and arrays) of the same type with `=` and `!=`. The
-- semantics only compares scalars.

type
  r: record a: boolean; b: 0 .. 1; end;

var
  x: r;
  y: r;
  z: boolean;

startstate begin
  x.a := true;
  x.b := 0;
  y.a := true;
  y.b := 0;
  z := false;
end;

rule begin
  z := x = y;
end;
