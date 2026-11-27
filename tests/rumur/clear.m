-- rumur_flags: ['--deadlock-detection', 'off']

-- clear sets every scalar to the first value of its type: the lower bound of a
-- range, the first constant of an enum, and false for a boolean.

var
  b : boolean;
  n : 3..5;
  e : enum { red, green, blue };
  r : record x : 3..5; y : boolean; end;
  a : array [0..1] of 3..5;

startstate begin
  b := true; n := 5; e := blue; r.x := 5; r.y := true; a[0] := 5; a[1] := 4;
  clear b; clear n; clear e; clear r; clear a;
end;

rule begin end;

invariant "boolean" b = false;
invariant "range" n = 3;
invariant "enum" e = red;
invariant "record" r.x = 3 & r.y = false;
invariant "array" a[0] = 3 & a[1] = 3;
