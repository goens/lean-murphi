-- rumur_exit_code: 1

-- Scalarsets with different bounds are different types, so a value of one
-- cannot be assigned to the other, even where it would fit.

var
  x: scalarset(2);
  y: scalarset(3);

startstate begin
  clear x;
  clear y;
end;

ruleset i: scalarset(2) do
  rule begin
    y := i;
  end;
end;
