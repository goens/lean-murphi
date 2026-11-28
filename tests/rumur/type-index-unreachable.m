-- rumur_exit_code: 1

-- An array indexed by an enumeration cannot be indexed by an integer, even
-- where the index is never evaluated.

type
  color: enum { red, green };

var
  a: array [color] of boolean;
  x: 0 .. 1;

startstate begin
  x := 0;
  a[red] := false;
  a[green] := false;
end;

rule x = 1 ==> begin
  a[0] := true;
end;
