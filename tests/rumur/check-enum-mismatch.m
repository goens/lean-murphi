-- rumur_exit_code: 1

-- A constant of one enum cannot be assigned to a variable of another enum.

var
  e : enum { red, green };
  f : enum { up, down };

startstate begin
  e := up;
end;

rule begin end;
