-- rumur_flags: ['--deadlock-detection', 'off']
-- lean_expect: reject (functions with side effects are outside the fragment)
-- rumur_pure: ['writes_local_alias']
-- rumur_impure: ['writes_global_alias', 'writes_global_field_alias']

-- Writing through an alias counts as writing the aliased variable.

var
  x: boolean;
  r: record b: boolean; end;

function writes_local_alias(): boolean; var y: boolean; begin
  alias a: y do
    a := true;
  end;
  return y;
end;

function writes_global_alias(): boolean; begin
  alias a: x do
    a := true;
  end;
  return true;
end;

function writes_global_field_alias(): boolean; begin
  alias a: r.b do
    a := true;
  end;
  return true;
end;

startstate begin
  x := true;
  r.b := true;
end;
