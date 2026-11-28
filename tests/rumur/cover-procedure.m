-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'cover "wrapped" hit')

-- A cover statement in a procedure counts for the rule that calls it.

var
  x: 0 .. 3;

procedure inc(var n: 0 .. 3); begin
  if n = 3 then
    n := 0;
    cover "wrapped" true;
  else
    n := n + 1;
  end;
end;

startstate begin
  x := 0;
end;

rule begin
  inc(x);
end;
