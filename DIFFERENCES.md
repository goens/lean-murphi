# Differences from rumur

Our semantics are based on [rumur](https://github.com/Smattr/rumur/)'s
implementation of murphi, with extensions, at commit
[903a90cc783f0081d047c09fba2598839f19bd68](https://github.com/Smattr/rumur/commit/903a90cc783f0081d047c09fba2598839f19bd68).

The semantics are tested to be _sound_ with regards to rumur, i.e. if both produce an
output, the outputs agree. (This is only tested via differential testing though, not 
verified). This document explains what falls outside of this intersection (i.e. 
mostly what behaviour of rumur we don't support or don't modl).

There is distinction between the two modes of importing murphi models, as `.m` files with 
the `murphi_file` and `murphi_dir` commands, as well as embedded Murphi code in Lean 
with `[murϕ| …]` expressions.  This file documents differences in the supported fragment 
for both cases.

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
  - From rumur's extensions: bitwise operators and shifts,
    octal literals (rejected, as are Lean's `0b` and `0o`), `undefined` as
    an expression, unicode operators, smart quotes, escapes in strings, several
    names in one constant or type declaration, messages before the expression
    in `assert` and after it in `invariant` and `assume`, and trailing commas
    in enums.

## The EDSL (`[murϕ| …]` in Lean)

Everything for imported files, and additionally:

- C-style comments are not comments; use `--` or `/- … -/`.
- Keywords, `true` and `false` must be in lowercase.

## Checking

- There is no symmetry reduction for scalarsets, so the number of states is the
  one rumur reports with `--symmetry-reduction off`.
- rumur's default `--value-type auto` is not modelled: it picks the narrowest
  integer type that holds every number in the model, while the semantics uses
  `Config.valueType`, `int32` by default. To agree with the semantics, rumur
  must be run with the matching `--value-type`, e.g. `int32_t`.
- The semantics gives a meaning to any program, and agrees with rumur on
  well-formed programs (`Program.WellFormed`), which `Program.check` checks
  first. These include the restrictions of the fragment below.
- rumur lets rules write loop and ruleset variables (directly, through an
  alias, or as a `var` argument). The semantics binds them to read-only
  values, so such programs are rejected.
- rumur wraps literals that do not fit the value type, and evaluates
  constants (global and local) at compile time without overflow checks,
  wrapping the result. Programs with such literals, or with constants that
  overflow while being evaluated, are rejected.
- rumur declares the constants of an enumeration as soon as it reads it, so a
  later part of the same type (e.g. a range bound in the next record field)
  can use them. The semantics declares them after the whole type, so such
  programs are rejected.
- rumur crashes on rulesets with `:=` quantifiers. The semantics gives them the 
  expected meaning, but they cannot be tested against rumur.
- rumur compares records and arrays of the same type with `=` and `!=`. The
  semantics only compares scalars, so such programs are rejected.
- rumur gives `c ? a : b` the type of `a` without checking `b`, so that the
  value of `b` may not fit where it is used. Programs whose branches have
  incompatible types are rejected.
- rumur rejects `put` of an expression of a complex type that is not a
  designator. The semantics accepts it.
- An `assume` reached while evaluating an invariant, a top-level assumption, a
  global cover or a liveness property (in a function it calls) makes rumur drop
  the state, while the
  semantics would report an error. Such programs are rejected.
- Covers: the semantics only counts cover statements in valid transitions,
  while rumur also counts those in transitions that a failed assumption
  discards. Programs with cover statements and assumptions are rejected. So are
  programs with two covers with the same message, as the semantics identifies
  covers by their messages, and with cover statements in functions, as calls
  in expressions do not record them. Covers without a message are rejected too:
  rumur names them by their expression, but the C code it generates for them
  does not compile.

## Reported errors

The test driver compares errors by their kind, without the names rumur reports:

- Unnamed invariants and liveness properties: rumur numbers them (`invariant 1
  failed`, `liveness property 1 violated`), the semantics does not.
- An `assert` without a message: rumur reports it by the text of its
  expression, the semantics has no message.
