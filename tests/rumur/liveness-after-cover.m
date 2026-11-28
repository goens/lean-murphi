-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'cover "x is 1" not hit')

-- A cover that is not hit is reported, and liveness is then not checked,
-- although the liveness property does not hold either.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule begin
  x := 0;
end;

cover "x is 1" x = 1;

liveness "x is 1 again" x = 1;
