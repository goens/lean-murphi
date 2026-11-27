-- rumur_exit_code: 1

-- Records with different field names cannot be assigned to each other.

var
  r : record x : boolean; end;
  s : record y : boolean; end;

startstate begin
  s.y := true;
  r := s;
end;

rule begin end;
