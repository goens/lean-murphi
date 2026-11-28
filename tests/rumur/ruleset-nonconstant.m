-- rumur_exit_code: 1

-- The bounds of a ruleset quantifier must be constant: a ruleset variable is
-- not.

var
  x: 0 .. 5;

startstate begin
  x := 0;
end;

ruleset i: 0 .. 1 do
  ruleset j := i to 1 do
    rule begin
      x := j;
    end;
  end;
end;
