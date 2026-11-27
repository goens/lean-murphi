-- rumur_flags: ['--deadlock-detection', 'off']
-- lean_expect: reject (functions with side effects are outside the fragment)
-- rumur_pure: ['reads_global', 'writes_local', 'clears_local', 'undefines_local']
-- rumur_impure: ['writes_global', 'writes_global_field', 'clears_global', 'undefines_global']

-- Writing a global variable (or part of one) makes a function impure; writing
-- its own locals does not.

var
  x: boolean;
  r: record b: boolean; end;

function reads_global(): boolean; begin
  return x;
end;

function writes_local(): boolean; var y: boolean; begin
  y := true;
  return y;
end;

function clears_local(): boolean; var y: boolean; begin
  clear y;
  return y;
end;

function undefines_local(): boolean; var y: boolean; begin
  undefine y;
  return true;
end;

function writes_global(): boolean; begin
  x := true;
  return true;
end;

function writes_global_field(): boolean; begin
  r.b := true;
  return true;
end;

function clears_global(): boolean; begin
  clear x;
  return true;
end;

function undefines_global(): boolean; begin
  undefine x;
  return true;
end;

startstate begin
  x := true;
  r.b := true;
end;
