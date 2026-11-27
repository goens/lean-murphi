-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'read of undefined value')

-- An error while evaluating a global cover is an error.

var
  x: boolean;
  y: boolean;

startstate begin
  x := false;
end;

cover "y is true" y;
