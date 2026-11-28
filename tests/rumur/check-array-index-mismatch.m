-- rumur_exit_code: 1

-- Arrays with different index types cannot be assigned to each other.

var
  a : array [0..1] of boolean;
  b : array [0..2] of boolean;

startstate begin
  for i : 0..2 do b[i] := true; end;
  a := b;
end;

rule begin end;
