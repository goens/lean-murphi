# TODO

## EDSL

Models that the EDSL cannot read are marked `lean skip -- unimplemented (…)` in
`tests/rumur-suite/expected`, with the first construct that blocks each one.
Differences that are accepted are in `DIFFERENCES.md`.

- Standard Murphi (the Release 3.1 manual) that the EDSL does not read yet:
  - Empty statement lists (`if c then end`)
  - A negation as the operand of a comparison (`x = !y`): `!` has precedence 50 in the EDSL. In rumur it binds more loosely than comparisons, but is still accepted as a prefix there.
- rumur extensions:
  - A trailing comma in an enum
  - Several names in one constant or type declaration (`A, B: 10`)
  - Messages before the expression in `assert`, and after it in `invariant`
  - Unicode operators (`≔`, `×`, `∨`, …), smart quotes, escapes in strings
  - Octal literals (`010` is 8), and `undefined` as an expression

## Fragment

- Symmetry reduction for scalarsets, to match rumur's state counts with its default `--symmetry-reduction`
- Bitwise operators and shifts (a rumur extension): `^`, `~`, `<<`, `>>`, and `&`/`|` on integers
- Checker options that `lake test` skips: `--deadlock-detection stuck`, `--bound`, `--max-errors`

## Semantics

- Add a rumur test for passing an undefined value as a value parameter (the semantics makes it a "read of undefined value" error)
- Well-formedness (`WellFormed.lean`, checked by `Program.check`): it covers names, scopes, returns, writes, constant expressions and types so far. Still missing:
  - Literals that don't fit the value type: they are rejected only when evaluated, so on a reachable path the model counts as failing instead of being rejected. rumur wraps them (`tests/rumur/int-int8-literal-*.m`), and wraps constant declarations computed at compile time (`int-int8-const-decl-wraps.m`), which the semantics rejects as an overflow. That last one breaks the soundness criterion (rumur says ok, the semantics reports an error), so it should be rejected.
  - Possibly: type safety, i.e. a well-formed program never raises a `static` error. A `static` error at run time in a program that rumur accepts is a disagreement with rumur.
- Integers: mirror rumur's `--value-type auto` (the narrowest type holding every numeric literal, constant range bound and enum size, see `rumur/src/ValueType.cc`); `Config.valueType` currently defaults to `int32`.
- Prove `procApprox_returnsDefined` (`Lemmas.lean`). It needs a lemma about statements: if `Statement.denoteList body ctx` ends in `return v`, then `v ≠ undef` (given `ctx.ReturnsDefined`). That lemma is mostly unfolding of the `StmtM` stack (`ExceptT`/`StateM`, lifts from `StoreM`, `whileLoop`, `forM`), so it's a good test case for `Std.Do`/`mvcgen`.
- If side-effecting functions are ever supported (see `Purity.lean`), switching the expression monad from `ReaderT Store` to `StateT Store` needs a local `MonadReaderOf σ (StateT σ m)` instance (`read := get`) so that `read` keeps working. It's not in core or Batteries, probably because it would clash with an outer `ReaderT` of the same type.
