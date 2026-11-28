-- checker_output: re.compile(r'\b3 states\b')

-- Is a variable that was assigned and then undefined the same as one that was
-- never assigned? The state (U, true) is reached both ways; if rumur treats them
-- as the same state there are 3 reachable states, otherwise 4.

var
  x: boolean;
  y: boolean;

startstate begin
  y := false;
end;

rule "assign x" isundefined(x) & !y ==> begin
  x := true;
end;

rule "undefine x" !isundefined(x) ==> begin
  undefine x;
  y := true;
end;

rule "set y" isundefined(x) & !y ==> begin
  y := true;
end;

rule "reset y" y ==> begin
  y := false;
end;
