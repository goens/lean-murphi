-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b6 states\b')

-- Aliases are references: updating e updates mem[1].

const
  N: 2;

type
  idx: 1 .. N;
  entry: record a: 0 .. 5; b: boolean; end;

var
  mem: array [idx] of entry;

rule "bump" mem[1].a < 5 ==> begin
  alias e: mem[1] do
    e.a := e.a + 1;
  endalias;
end;

startstate begin
  for i: idx do
    mem[i].a := 0;
    mem[i].b := false;
  endfor;
end;

invariant "second untouched" mem[2].a = 0;
