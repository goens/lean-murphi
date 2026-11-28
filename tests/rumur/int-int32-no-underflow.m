-- rumur_flags: ['--value-type', 'int32_t']
-- checker_exit_code: 1
-- checker_output: re.compile(r'deadlock')

-- int-auto-uint8-underflow.m with a signed value type, which both rumur and
-- the semantics are run with: `x - 1` no longer overflows, and the rule never
-- changes the state, so it deadlocks.

var
  x: 0 .. 3;
  y: boolean;

startstate begin
  x := 0;
  y := true;
end;

rule begin
  y := x - 1 < 0;
end;
