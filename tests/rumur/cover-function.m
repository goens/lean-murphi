-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'cover "in a function" hit')

-- A cover statement in a function, called from a guard. Function calls in
-- expressions do not record covers in the semantics, so it rejects the model.

var
  x: boolean;

function ok(b: boolean): boolean; begin
  cover "in a function" true;
  return !b;
end;

startstate begin
  x := false;
end;

rule ok(x) ==> begin
  x := false;
end;
