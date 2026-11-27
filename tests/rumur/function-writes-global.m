-- rumur_flags: ['--deadlock-detection', 'off']
-- lean_expect: reject (functions with side effects are outside the fragment)
-- checker_output: re.compile(r'\b2 states\b')

-- A function without var parameters can write a global variable, and the write
-- takes effect: the rule reaches a second state only through the side effect.

var
  x: 0 .. 1;
  y: boolean;

function f(): boolean; begin
  x := 1;
  return true;
end;

startstate begin
  x := 0;
  y := true;
end;

rule begin
  y := f();
end;
