-- rumur_exit_code: 1

-- The bounds of a ruleset quantifier must be constant: a ruleset variable is
-- not. (rumur crashes on rulesets with `:=` quantifiers, so this uses a range.)

var
  x: 0 .. 5;

startstate begin
  x := 0;
end;

ruleset i: 0 .. 1 do
  ruleset j: i .. 1 do
    rule begin
      x := j;
    end;
  end;
end;
