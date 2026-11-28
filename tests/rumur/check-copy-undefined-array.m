-- rumur_flags: ['--deadlock-detection', 'off']

-- Copying an array with an undefined element is allowed, unlike copying an
-- undefined scalar: the element stays undefined in the copy.

var
  a1 : array [0..1] of 0..9;
  a2 : array [0..1] of 0..9;

startstate begin
  a2[1] := 3;
  a1 := a2;
end;

rule begin end;

invariant "undefined element copied as undefined" isundefined(a1[0]);
invariant "defined element copied" a1[1] = 3;
