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

## Semantics

- Add rumur tests for:
  - passing an undefined value as a value parameter (the semantics now makes it a "read of undefined value" error)
  - `isundefined` on records and arrays (compare with rumur's `isundefined-record.m`, `isundefined-array.m` and the other `isundefined-*` tests)
  - `for` loop steps: rumur makes a step of 0, or one going the wrong way at runtime, a runtime error; `rangeValues` gives an empty loop for the wrong direction
- Static well-formedness pass: some errors that rumur reports at compile time are only raised by the semantics when the offending code runs, so a program with the error on an unreachable path gets a meaning instead of being rejected. A syntactic check done once up front (like `Purity.lean`) should cover them, e.g. `return e` in a rule or procedure, a bare `return` in a function (`tests/rumur/return-*.m`), and the shape mismatches that `Ty.check` reports as `static`. Also duplicate declarations in one scope: a global `true`/`false` is a duplicate of the built-ins, and `boolean` is a keyword that can't be declared at all (`tests/rumur/builtin-*.m`); the semantics currently lets both shadow silently.
- Integers: mirror rumur's `--value-type auto` (the narrowest type holding every numeric literal, constant range bound and enum size, see `rumur/src/ValueType.cc`); `Config.valueType` currently defaults to `int64`. Unary minus is missing from the AST and EDSL; once added, `-MIN` must overflow (`tests/rumur/int-int8-neg-overflow.m`). Also check how rumur's `for` loops handle a counter stepping past the value type (rumur's `for-step-neg-overflow*.m`).
- Prove `procApprox_returnsDefined` (`Lemmas.lean`). It needs a lemma about statements: if `Statement.denoteList body ctx` ends in `return v`, then `v ≠ undef` (given `ctx.ReturnsDefined`). That lemma is mostly unfolding of the `StmtM` stack (`ExceptT`/`StateM`, lifts from `StoreM`, `whileLoop`, `forM`), so it's a good test case for `Std.Do`/`mvcgen`.
- If side-effecting functions are ever supported (see `Purity.lean`), switching the expression monad from `ReaderT Store` to `StateT Store` needs a local `MonadReaderOf σ (StateT σ m)` instance (`read := get`) so that `read` keeps working. It's not in core or Batteries, probably because it would clash with an outer `ReaderT` of the same type.
