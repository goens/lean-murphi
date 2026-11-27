-- rumur_flags: ['--value-type', 'int8_t', '--deadlock-detection', 'off']
-- checker_output: re.compile(r'\b1 states\b')

-- A negated number is a literal, also with parentheses (they are not part of
-- the AST): -(128) is the minimum of int8_t, although 128 does not fit.

var
  x: -128 .. 127;

startstate begin
  x := -(128);
end;

invariant x = -128;
