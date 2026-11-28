-- rumur_exit_code: 1

-- A field must exist in the record, even where it is never accessed.

var
  r: record a: boolean; end;
  x: 0 .. 1;

startstate begin
  x := 0;
  r.a := false;
end;

rule x = 1 ==> begin
  r.b := true;
end;
