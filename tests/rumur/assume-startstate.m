-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- A startstate that ends in a failed assume statement gives no state, and
-- neither does one whose state fails a top-level assumption.

var
  x: 0 .. 2;

startstate begin
  x := 0;
end;

startstate begin
  x := 1;
  assume x = 0;
end;

startstate begin
  x := 2;
end;

rule begin
end;

assume x != 2;
