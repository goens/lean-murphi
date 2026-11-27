-- rumur_flags: ['--deadlock-detection', 'off']

-- Copying a record with an undefined field is allowed, unlike copying an
-- undefined scalar: the field stays undefined in the copy.

var
  r1 : record f : 0..9; g : boolean; end;
  r2 : record f : 0..9; g : boolean; end;

startstate begin
  r2.g := true;
  r1 := r2;
end;

rule begin end;

invariant "undefined field copied as undefined" isundefined(r1.f);
invariant "defined field copied" r1.g = true;
