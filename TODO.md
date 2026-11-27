# TODO

## EDSL

Models that the EDSL cannot read are marked `lean skip -- unimplemented (…)` in
`tests/rumur-suite/expected`, with the first construct that blocks each one.

- Standard Murphi (the Release 3.1 manual) that the EDSL does not read yet:
  - C-style comments `/* … */` (79 of rumur's models)
  - Keywords are case-insensitive (`Rule`, `TRUE`, `Boolean`)
  - Identifiers are Lean's identifier tokens, which only approximate Murphi's (letters, digits and underscores, starting with a letter; those starting with `_` are reserved). Lean's allow `.`, `'`, `!`, `?`, unicode letters and `«…»`, and Lean's keywords (`fun`, `let`, `at`, `by`, …) cannot be used as Murphi identifiers. Compare with rumur's lexer too.
  - Declaration sections must come in the order `const`, `type`, `var`, each at most once, and before all procedures; Murphi allows any order and interleaving
  - Empty statement lists (`if c then end`)
  - Expansions (`macro_rules`) for syntax that is declared but never expanded: `put`, `switch` (whose cases also need `;` between statements), and `alias … do <rules> end` around rules (which also needs to allow a trailing `;`)
  - A negation as the operand of a comparison (`x = !y`): `!` has precedence 50 in the EDSL. In rumur it binds more loosely than comparisons, but is still accepted as a prefix there.
- rumur extensions:
  - Optional semicolons: after declarations, rules and the last statement, after function headers, and between formal parameters; empty declarations (`;;`)
  - Several names in one constant or type declaration (`A, B: 10`)
  - Messages before the expression in `assert`, and after it in `invariant`
  - Unicode operators (`≔`, `×`, `∨`, …), smart quotes, escapes in strings
  - Octal literals (`010` is 8), and `undefined` as an expression

## Fragment

- `scalarset`, with symmetry reduction to match rumur's state counts
- Properties of the explored state space: `cover` and `liveness` (rumur extensions); also `assume` (a rumur extension)
- Bitwise operators and shifts (a rumur extension): `^`, `~`, `<<`, `>>`, and `&`/`|` on integers
- Checker options that `lake test` skips: `--deadlock-detection stuck`, `--bound`, `--max-errors`

## Semantics

- Add a rumur test for passing an undefined value as a value parameter (the semantics makes it a "read of undefined value" error)
- Static well-formedness pass: some errors that rumur reports at compile time are only raised by the semantics when the offending code runs, so a program with the error on an unreachable path gets a meaning instead of being rejected. A syntactic check done once up front (like `Purity.lean`) should cover them, e.g. `return e` in a rule or procedure, a bare `return` in a function (`tests/rumur/return-*.m`), and the shape mismatches that `Ty.check` reports as `static`. Also duplicate declarations in one scope: a global `true`/`false` is a duplicate of the built-ins, and `boolean` is a keyword that can't be declared at all (`tests/rumur/builtin-*.m`); the semantics currently lets both shadow silently. Literals that don't fit the value type belong there too: they are rejected only when evaluated, so on a reachable path the model counts as failing instead of being rejected. rumur wraps them (`tests/rumur/int-int8-literal-*.m`), and wraps constant declarations computed at compile time (`int-int8-const-decl-wraps.m`), which the semantics rejects as an overflow. rumur's suite adds more (the `lean` lines "no well-formedness pass yet" in `tests/rumur-suite/expected`): duplicate record fields and state variables, functions used before their declaration, constants defined by function calls, constant `for` steps of 0 or going the wrong way (rumur takes a missing step to be 1 here, so constant bounds going down without a step are rejected too), empty index ranges, and `isundefined` on arrays, records and non-designators.
- Integers: mirror rumur's `--value-type auto` (the narrowest type holding every numeric literal, constant range bound and enum size, see `rumur/src/ValueType.cc`); `Config.valueType` currently defaults to `int64`.
- Prove `procApprox_returnsDefined` (`Lemmas.lean`). It needs a lemma about statements: if `Statement.denoteList body ctx` ends in `return v`, then `v ≠ undef` (given `ctx.ReturnsDefined`). That lemma is mostly unfolding of the `StmtM` stack (`ExceptT`/`StateM`, lifts from `StoreM`, `whileLoop`, `forM`), so it's a good test case for `Std.Do`/`mvcgen`.
- If side-effecting functions are ever supported (see `Purity.lean`), switching the expression monad from `ReaderT Store` to `StateT Store` needs a local `MonadReaderOf σ (StateT σ m)` instance (`read := get`) so that `read` keeps working. It's not in core or Batteries, probably because it would clash with an outer `ReaderT` of the same type.
