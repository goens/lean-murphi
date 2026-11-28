-- rumur_exit_code: 1

-- A record cannot be assigned to a boolean.

var
  b : boolean;
  r : record x : boolean; end;

startstate begin
  r.x := true;
  b := r;
end;

rule begin end;
