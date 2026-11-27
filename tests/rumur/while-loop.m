-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- A while loop.

const
  N: 10;

type
  t: 0 .. 100;

var
  x: t;

startstate begin
  x := 0;
  while x < N do
    x := x + 1;
  endwhile;
end;

invariant "is N" x = N;
