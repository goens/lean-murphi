-- rumur_exit_code: 1

-- A boolean cannot be assigned to a range, even 0..1.

var
  n : 0..1;
  b : boolean;

startstate begin
  b := true;
  n := b;
end;

rule begin end;
