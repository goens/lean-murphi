-- rumur_flags: ['--deadlock-detection', 'off']
-- lean_expect: reject (functions with side effects are outside the fragment)
-- rumur_pure: ['negate', 'calls_pure', 'pure_recursive']
-- rumur_impure: ['writes', 'calls_impure', 'calls_writing_procedure', 'impure_recursive']

-- A function is impure if it calls an impure function or a procedure that
-- writes a global. Recursion on its own does not make a function impure.

var
  x: boolean;
  n: 0 .. 3;

procedure write_global(); begin
  x := true;
end;

function negate(b: boolean): boolean; begin
  return !b;
end;

function writes(): boolean; begin
  x := true;
  return true;
end;

function calls_pure(): boolean; begin
  return negate(true);
end;

function calls_impure(): boolean; begin
  return writes();
end;

function calls_writing_procedure(): boolean; begin
  write_global();
  return true;
end;

function pure_recursive(k: 0 .. 3): boolean; begin
  if k = 0 then return true; end;
  return pure_recursive(k - 1);
end;

function impure_recursive(k: 0 .. 3): boolean; begin
  if k = 0 then
    x := true;
    return true;
  end;
  return impure_recursive(k - 1);
end;

startstate begin
  x := true;
  n := 0;
end;
