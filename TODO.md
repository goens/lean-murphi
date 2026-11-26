# TODO

- Add operator precedence to EDSL
- Add EDSL expansions (`macro_rules`) for syntax that is declared but never expanded:
  - `forall … endforall` and `exists … endexists` expressions
  - `procedure` declarations
  - procedure call statements `p(args)`
  - `clear`, `switch` and `put` statements
  - `alias … do <rules> endalias` around rules
- Support guard-less rules (`rule begin … end`) in the EDSL
- Keep the `by` step of `for` quantifiers in the EDSL (currently always `none`)
- Check `startstate` with local declarations in the EDSL (expansion builds a list of lists of declarations, `Rule.startstate` expects a flat list)
