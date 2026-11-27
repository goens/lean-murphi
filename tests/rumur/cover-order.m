-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'cover "y set" not hit')

-- Covers that are not hit are reported in the order of the source, global
-- covers and cover statements alike: rumur reports "x was 2" first, which
-- `lake test` compares.

var
  x: 0 .. 2;
  y: boolean;

startstate begin
  x := 0;
  y := false;
end;

cover "x was 2" x = 2;

rule x < 1 ==> begin
  x := x + 1;
end;

rule x = 2 ==> begin
  cover "y set" true;
  y := true;
end;
