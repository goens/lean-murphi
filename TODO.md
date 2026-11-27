# TODO

- Add EDSL expansions (`macro_rules`) for syntax that is declared but never expanded:
  - `switch` and `put` statements
  - `alias … do <rules> endalias` around rules
- Keep the `by` step of `for` quantifiers in the EDSL (currently always `none`)
- EDSL: declaration sections must come in the order `const`, `type`, `var`, each at most once, and before all procedures; Murphi allows any order and interleaving

## Semantics

- Add rumur tests for:
  - passing an undefined value as a value parameter (the semantics now makes it a "read of undefined value" error)
  - `isundefined` on records and arrays (compare with rumur's `isundefined-record.m`, `isundefined-array.m` and the other `isundefined-*` tests)
  - `for` loop steps: rumur makes a step of 0, or one going the wrong way at runtime, a runtime error; `rangeValues` gives an empty loop for the wrong direction
- Static well-formedness pass: some errors that rumur reports at compile time are only raised by the semantics when the offending code runs, so a program with the error on an unreachable path gets a meaning instead of being rejected. A syntactic check done once up front (like `Purity.lean`) should cover them, e.g. `return e` in a rule or procedure, a bare `return` in a function (`tests/rumur/return-*.m`), and the shape mismatches that `Ty.check` reports as `static`. Also duplicate declarations in one scope: a global `true`/`false` is a duplicate of the built-ins, and `boolean` is a keyword that can't be declared at all (`tests/rumur/builtin-*.m`); the semantics currently lets both shadow silently. Literals that don't fit the value type belong there too: they are rejected only when evaluated, so on a reachable path the model counts as failing instead of being rejected. rumur wraps them (`tests/rumur/int-int8-literal-*.m`), and wraps constant declarations computed at compile time (`int-int8-const-decl-wraps.m`), which the semantics rejects as an overflow.
- Integers: mirror rumur's `--value-type auto` (the narrowest type holding every numeric literal, constant range bound and enum size, see `rumur/src/ValueType.cc`); `Config.valueType` currently defaults to `int64`. Also check how rumur's `for` loops handle a counter stepping past the value type (rumur's `for-step-neg-overflow*.m`).
- Prove `procApprox_returnsDefined` (`Lemmas.lean`). It needs a lemma about statements: if `Statement.denoteList body ctx` ends in `return v`, then `v ≠ undef` (given `ctx.ReturnsDefined`). That lemma is mostly unfolding of the `StmtM` stack (`ExceptT`/`StateM`, lifts from `StoreM`, `whileLoop`, `forM`), so it's a good test case for `Std.Do`/`mvcgen`.
- If side-effecting functions are ever supported (see `Purity.lean`), switching the expression monad from `ReaderT Store` to `StateT Store` needs a local `MonadReaderOf σ (StateT σ m)` instance (`read := get`) so that `read` keeps working. It's not in core or Batteries, probably because it would clash with an outer `ReaderT` of the same type.
