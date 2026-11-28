-- checker_exit_code: 1
-- checker_output: re.compile(r'deadlock')

-- A rule that ends in a failed assume statement has no successor, so it does
-- not count against a deadlock: the startstate is deadlocked.

var
  x: boolean;

startstate begin
  x := false;
end;

rule begin
  x := !x;
  assume x = false;
end;
