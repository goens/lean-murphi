-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'liveness property 2 violated')

-- Unnamed liveness properties are numbered, counting the instances before
-- them.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule begin
  x := 0;
end;

liveness x = 0;

liveness x = 1;
