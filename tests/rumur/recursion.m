-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- A recursive function.

const
  N: 5;

type
  t: 0 .. 200;

var
  x: t;

function fact(n: t): t;
begin
  if n = 0 then
    return 1;
  else
    return n * fact(n - 1);
  endif;
end;

startstate begin
  x := fact(N);
end;

invariant "is 120" x = 120;
