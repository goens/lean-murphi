-- checker_exit_code: 1
-- checker_output: re.compile(r'invariant "mutex" failed')

-- The same protocol as mutex.m, but entering ignores the lock.

const
  N: 2;

type
  pid: 1 .. N;
  state: enum { idle, trying, critical };

var
  st: array [pid] of state;

ruleset i: pid do
  rule "try" st[i] = idle ==> begin
    st[i] := trying;
  end;

  rule "enter" st[i] = trying ==> begin
    st[i] := critical;
  end;

  rule "exit" st[i] = critical ==> begin
    st[i] := idle;
  end;
endruleset;

startstate begin
  for i: pid do
    st[i] := idle;
  endfor;
end;

invariant "mutex"
  forall i: pid do forall j: pid do
    st[i] = critical & st[j] = critical -> i = j
  endforall endforall;
