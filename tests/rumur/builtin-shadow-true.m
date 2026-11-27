-- rumur_flags: ['--deadlock-detection', 'off']

-- A local declaration shadows the built-in `true`: in the startstate, `true` is
-- a local variable holding false.

var
  x: boolean;

startstate var true: boolean; begin
  true := false;
  x := true;
end;

invariant !x;
