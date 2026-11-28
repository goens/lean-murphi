-- checker_exit_code: 1
-- checker_output: re.compile(r'liveness property "x is 2" violated')

-- The only way to x = 2 goes through x = 1, which the assumption drops, so it
-- does not count as a path.

var
  x: 0 .. 2;

startstate begin
  x := 0;
end;

rule x = 0 ==> begin
  x := 1;
end;

rule x = 1 ==> begin
  x := 2;
end;

rule begin
  x := x;
end;

assume "x is not 1" x != 1;

liveness "x is 2" x = 2;
