-- rumur_flags: ['--deadlock-detection', 'off']

-- rumur declares the constants of an enumeration as soon as it reads it, so a
-- later bound in the same type can use them. The semantics declares them after
-- the whole type, so such programs are not well-formed.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule
  var r: record
    c: enum { A, B };
    n: 0 .. (A = A ? 1 : 0);
  end;
begin
  r.n := 1;
  x := r.n;
end;
