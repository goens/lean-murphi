-- rumur_exit_code: 1

-- A procedure has no result, so it cannot be called in an expression, even
-- where the call never runs.

var
  x: boolean;

procedure p(); begin
end;

startstate begin
  x := false;
end;

rule x ==> begin
  x := p();
end;
