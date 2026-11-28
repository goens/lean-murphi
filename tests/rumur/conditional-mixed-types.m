-- rumur_flags: ['--deadlock-detection', 'off']

-- rumur gives `c ? a : b` the type of `a` without checking `b`, so here it
-- assigns `true` to a range variable. The semantics rejects branches of
-- incompatible types.

var
  x: 0 .. 1;
  c: boolean;

startstate begin
  x := 0;
  c := false;
end;

rule begin
  c := !c;
  x := c ? 1 : true;
end;
