-- rumur_flags: ['--deadlock-detection', 'off']
-- lean_expect: reject (functions with side effects are outside the fragment)
-- rumur_impure: ['unused_var_param', 'written_var_param', 'global_var_arg', 'local_var_arg']

-- Any var parameter makes a function impure, whether it is written or not.
--
-- Calling a procedure with a var parameter does too, even if the argument is a
-- local (`local_var_arg`): rumur considers every procedure with a var parameter
-- impure, and any function calling it. `Purity.lean` is more precise here: it
-- looks at what the procedure writes and at the argument, and accepts
-- `local_var_arg`.

var
  x: boolean;

procedure set_param(var z: boolean); begin
  z := true;
end;

function unused_var_param(var y: boolean): boolean; begin
  return true;
end;

function written_var_param(var y: boolean): boolean; begin
  y := true;
  return true;
end;

function global_var_arg(): boolean; begin
  set_param(x);
  return true;
end;

function local_var_arg(): boolean; var y: boolean; begin
  set_param(y);
  return y;
end;

startstate begin
  x := true;
end;
