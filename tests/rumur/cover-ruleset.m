-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'cover "x is i" hit')

-- A cover in a ruleset is one cover, hit by any of its instances: x is never 1,
-- but the cover is hit by the instance i = 0.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule begin
  x := 0;
end;

ruleset i: 0 .. 1 do
  cover "x is i" x = i;
end;
