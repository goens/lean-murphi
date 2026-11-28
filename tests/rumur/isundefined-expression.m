-- rumur_exit_code: 1

-- `isundefined` only applies to designators, even where it is never evaluated.

var
  x: 0 .. 1;

startstate begin
  x := 0;
end;

rule x = 1 ==> begin
  if isundefined(x + 1) then
    x := 0;
  end;
end;
