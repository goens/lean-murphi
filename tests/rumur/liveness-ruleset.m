-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'liveness property "x is i" violated')

-- Unlike a cover, each instance of a liveness property in a ruleset is a
-- property: x = 0 is always reachable, but x = 1 is not.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule begin
  x := 0;
end;

ruleset i: 0 .. 1 do
  liveness "x is i" x = i;
end;
