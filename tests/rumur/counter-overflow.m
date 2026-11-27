-- checker_exit_code: 1
-- checker_output: re.compile(r'write of out-of-range value into x')

-- Without the guard, incrementing goes out of range.

const
  N: 3;

type
  ind: 0 .. N;

var
  x: ind;

rule "inc" true ==> begin
  x := x + 1;
end;

startstate begin
  x := 0;
end;
