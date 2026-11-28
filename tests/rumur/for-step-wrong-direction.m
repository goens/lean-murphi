-- checker_exit_code: 1
-- checker_output: re.compile(r'infinite loop due to step being in the wrong direction')

-- A step going away from the upper bound is a runtime error. The step is not
-- a constant here, as rumur rejects a constant one statically
-- (rumur's for-step-1.m).

var
  s: -1 .. 1;

startstate begin
  s := -1;
end;

rule begin
  for i := 0 to 2 by s do
  end;
end;
