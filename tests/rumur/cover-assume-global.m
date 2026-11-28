-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'cover "x set to 2" hit 1 times')

-- As cover-assume.m, with a top-level assumption: rumur counts the cover in
-- the transition to x = 2, whose state the assumption drops.

var
  x: 0 .. 2;

startstate begin
  x := 0;
end;

rule x < 2 ==> begin
  x := x + 1;
  if x = 2 then
    cover "x set to 2" true;
  end;
end;

assume x < 2;
