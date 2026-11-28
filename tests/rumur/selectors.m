-- checker_output: re.compile(r'\b2 states\b')

-- Designators with paths of different shapes: a whole variable (empty path),
-- a field (length 1), an index (length 1), and a field then an index (length 2).

var
  x : 0..9;
  a : array [0..1] of 0..9;
  r : record
        f : 0..9;
        b : array [0..1] of boolean;
      end;

startstate begin
  x := 5;           -- empty path
  r.f := 1;         -- field
  a[0] := 2;        -- index
  a[1] := 3;
  r.b[0] := false;  -- field, then index
  r.b[1] := true;
end;

rule begin
  r.b[0] := !r.b[0];  -- read and write through a path of length 2
end;

invariant "empty path" x = 5;
invariant "field" r.f = 1;
invariant "index" a[1] = 3;
invariant "field, then index" r.b[1] = true;
