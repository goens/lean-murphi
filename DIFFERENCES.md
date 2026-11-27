# Differences from rumur

Differences in how Murphi is read and reported that are accepted, rather than
left to do (see `TODO.md` for those). The semantics' differences on rumur's
models are the `lean` lines in `tests/rumur/expected` and
`tests/rumur-suite/expected`.

## Imported files (`murphi_file`, `murphi_dir`)

Files are read with the EDSL, which uses Lean's lexer, after a preprocessing
step (`preprocess` in `Murphi/Syntax/Import.lean`) that blanks out C-style
comments and writes rumur's keywords (and `true` and `false`) in lowercase, as
rumur matches them in any case. What remains:

- Lean's block comments `/- … -/` are comments too, so `x/-1` without spaces
  starts a comment.
- Identifiers are Lean's: besides letters, digits and underscores starting with
  a letter (rumur's `[[:alpha:]][_[:alnum:]]*`), they may contain `.`, `'`, `!`,
  `?`, unicode letters and `«…»`, and they may start with `_`. Lean's keywords
  (`fun`, `let`, `at`, `by`, …) cannot be used as identifiers.

## The EDSL (`[murϕ| …]` in Lean)

Everything for imported files, and as there is no preprocessing:

- C-style comments are not comments; use `--` or `/- … -/`.
- Keywords, `true` and `false` must be in lowercase.

## Reported errors

The test driver compares errors by their kind, without the names rumur reports:

- Unnamed invariants: rumur numbers them (`invariant 1 failed`), the semantics
  does not.
- An `assert` without a message: rumur reports it by the text of its
  expression, the semantics has no message.
