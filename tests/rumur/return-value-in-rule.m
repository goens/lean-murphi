-- rumur_exit_code: 1

-- A rule has no result, so `return e` in a rule body is rejected.

var
  x: boolean;

startstate begin
  x := true;
end;

rule begin
  return true;
end;
