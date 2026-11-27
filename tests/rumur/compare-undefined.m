-- checker_exit_code: 1

-- Can two undefined values be compared? No: rumur reports a read of an
-- undefined value.

var
  x: boolean;
  y: boolean;

startstate begin
  assert x = y "undefined values compare equal";
end;

rule begin
end;
