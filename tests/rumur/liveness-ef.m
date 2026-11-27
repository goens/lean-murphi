-- A liveness property is AG EF: from every state, x can become true, although
-- the path that keeps taking "stay" never makes it true (so G F x fails).

var
  x: boolean;

startstate begin
  x := false;
end;

rule "stay" !x ==> begin
  x := false;
end;

rule "flip" begin
  x := !x;
end;

liveness "x can become true" x;
