-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'liveness property "x is 0" violated')

-- Once x is 2, it stays 2, so x = 0 cannot be reached again.

var
  x: 0 .. 2;

startstate begin
  x := 0;
end;

rule x < 2 ==> begin
  x := x + 1;
end;

rule x = 1 ==> begin
  x := 0;
end;

rule x = 2 ==> begin
  x := 2;
end;

liveness "x is 0" x = 0;
