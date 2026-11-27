-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_exit_code: 1
-- checker_output: re.compile(r'cover "x" not hit')

-- Two covers with the same message are two covers in rumur. The semantics
-- identifies covers by their messages, so it rejects the model.

var
  x: boolean;

startstate begin
  x := false;
end;

cover "x" !x;
cover "x" x;
