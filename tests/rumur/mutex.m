-- checker_output: re.compile(r'\b8 states\b')

-- Mutual exclusion with a lock, using a ruleset and an array.

const
  N: 2;

type
  pid: 1 .. N;
  state: enum { idle, trying, critical };

var
  st: array [pid] of state;
  locked: boolean;

ruleset i: pid do
  rule "try" st[i] = idle ==> begin
    st[i] := trying;
  end;

  rule "enter" st[i] = trying & !locked ==> begin
    st[i] := critical;
    locked := true;
  end;

  rule "exit" st[i] = critical ==> begin
    st[i] := idle;
    locked := false;
  end;
endruleset;

startstate begin
  for i: pid do
    st[i] := idle;
  endfor;
  locked := false;
end;

invariant "mutex"
  forall i: pid do forall j: pid do
    st[i] = critical & st[j] = critical -> i = j
  endforall endforall;
