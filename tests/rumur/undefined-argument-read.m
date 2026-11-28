-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'read of undefined value in v')

-- An undefined value argument is an error where the parameter is read.

var
  x: 0 .. 1;
  y: 0 .. 1;

procedure p(v: 0 .. 1);
begin
  x := v;
end;

rule "call" x = 0 ==> begin
  p(y);
end;

startstate begin
  x := 0;
end;
