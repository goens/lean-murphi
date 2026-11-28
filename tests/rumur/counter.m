-- checker_output: re.compile(r'\b4 states\b')

-- A counter that wraps around.

const
  N: 3;

type
  ind: 0 .. N;

var
  x: ind;

rule "inc" x < N ==> begin
  x := x + 1;
end;

rule "reset" x = N ==> begin
  x := 0;
end;

startstate begin
  x := 0;
end;

invariant "bounded" x <= N;
