-- rumur_flags: ['--deadlock-detection', 'off']

-- rumur lets a rule write a loop variable: here it ends the loop after the
-- first iteration. The semantics binds loop variables to read-only values.

var
  x: 0 .. 5;

startstate begin
  x := 0;
end;

rule begin
  for i := 0 to 2 do
    i := 2;
    x := i;
  end;
end;
