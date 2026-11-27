# Differences from rumur

This project can import files with `murphi_file` and `murphi_dir` as well as embed Murphi code with `[murϕ| …]` expressions.
This file documents differences in the supported fragment for both cases.

## Imported files (`murphi_file`, `murphi_dir`)

- Lean's block comments `/- … -/` are comments too, so e.g. `x/-1` without spaces
  starts a comment, which would be a valid expression in rumur.
- Identifiers are Lean's: besides letters, digits and underscores starting with
  a letter (rumur's `[[:alpha:]][_[:alnum:]]*`), they may contain `.`, `'`, `!`,
  `?`, unicode letters and `«…»`, and they may start with `_`. Lean's keywords
  (`fun`, `let`, `at`, `by`, …) cannot be used as identifiers.
- Rumur's optional semicolons are not supported.
- As in the Murphi manual, all declarations come before the procedures, and
  those before the rules. Rumur allows them in any order, and functions in
  rulesets.
- Unsupported features:
  - From Murphi: empty statement lists (`if c then end`), a negation as the
    operand of a comparison (`x = !y`), and functions with side effects.
- There is no symmetry reduction for scalarsets, so the number of states is the
  one rumur reports with `--symmetry-reduction off`.
  - From rumur's extensions: `cover`, `liveness`, bitwise operators and shifts,
    octal literals, `undefined` as an expression, unicode operators, smart
    quotes, escapes in strings, several names in one constant or type
    declaration, messages before the expression in `assert` and after it in
    `invariant` and `assume`, and trailing commas in enums.

## The EDSL (`[murϕ| …]` in Lean)

Everything for imported files, and additionally:

- C-style comments are not comments; use `--` or `/- … -/`.
- Keywords, `true` and `false` must be in lowercase.

## Reported errors

The test driver compares errors by their kind, without the names rumur reports:

- Unnamed invariants: rumur numbers them (`invariant 1 failed`), the semantics
  does not.
- An `assert` without a message: rumur reports it by the text of its
  expression, the semantics has no message.

An `assume` statement reached while evaluating an invariant (in a function it
calls) makes rumur drop the state silently; the semantics reports the invariant
as failing to evaluate.
