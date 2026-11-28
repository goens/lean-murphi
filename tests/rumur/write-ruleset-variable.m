-- rumur_flags: ['--deadlock-detection', 'off']

-- rumur lets a rule write a ruleset variable, through an alias here. The
-- semantics binds ruleset variables to read-only values.

var
  x: 0 .. 5;

startstate begin
  x := 0;
end;

ruleset i: 0 .. 1 do
  rule begin
    alias j: i do
      j := 1;
    end;
    x := i;
  end;
end;
