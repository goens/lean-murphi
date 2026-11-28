-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b4 states\b')

-- Three flags indexed by a scalarset: without symmetry reduction there are
-- 2^3 = 8 states, with it only the number of flags set matters, so 4. The Lean
-- semantics is compared with the run without symmetry reduction.

type
  t: scalarset(3);

var
  a: array [t] of boolean;

startstate begin
  for i: t do
    a[i] := false;
  end;
end;

ruleset i: t do
  rule !a[i] ==> begin
    a[i] := true;
  end;
end;
