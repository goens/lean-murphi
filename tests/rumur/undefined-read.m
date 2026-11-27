-- checker_exit_code: 1
-- checker_output: re.compile(r'read of undefined value in y')

-- Reading a variable that was never assigned.

const
  N: 1;

type
  t: 0 .. N;

var
  x: t;
  y: t;

rule "copy" !isundefined(x) & x = 0 ==> begin
  x := y + 1;
end;

startstate begin
  x := 0;
end;
