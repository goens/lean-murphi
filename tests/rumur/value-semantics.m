-- checker_output: re.compile(r'\b2 states\b')

-- Assigning a record or an array copies it: changing the source afterwards does
-- not change the copy. Variables never share storage, so a location is always
-- inside exactly one variable.

type
  rec : record f : 0..9; end;
  arr : array [0..1] of 0..9;

var
  r1 : rec;
  r2 : rec;
  a1 : arr;
  a2 : arr;

startstate begin
  r2.f := 1;
  r1 := r2;
  r2.f := 2;

  a2[0] := 1;
  a2[1] := 1;
  a1 := a2;
  a2[0] := 2;
end;

rule begin
  r2.f := 5 - r2.f;   -- toggles between 2 and 3
  a2[0] := 5 - a2[0];
end;

invariant "record copy unchanged" r1.f = 1;
invariant "array copy unchanged" a1[0] = 1 & a1[1] = 1;
