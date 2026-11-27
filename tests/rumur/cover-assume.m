-- rumur_flags: ['--deadlock-detection', 'off']
-- checker_output: re.compile(r'cover "only in an aborted transition" hit 1 times')

-- rumur counts a cover statement hit in a rule that a failed assume then
-- aborts, although the transition does not exist (rumur reports 0 rules fired).
-- The semantics only counts valid transitions, so it rejects programs that
-- combine cover statements with assumptions.

var
  x: boolean;

startstate begin
  x := false;
end;

rule begin
  cover "only in an aborted transition" true;
  assume false;
end;
