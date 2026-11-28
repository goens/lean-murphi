# lean-murphi
An embedding of the Murphi model checking language into Lean, with a
denotational semantics aligned with [rumur](https://github.com/Smattr/rumur).

## Checking a model

```
lake exe murphi [--value-type TYPE] [--deadlock-detection off|stuttering] [--max-states N] FILE.m
```

reads `FILE.m` as the `murphi_file` command does, and checks it with the
semantics: it is rejected if it is not well-formed, and its states are explored
otherwise. The report and the exit code follow rumur's generated checker (0 if
no error is found, 1 otherwise, 2 if `--max-states`, by default 10000, is
reached). The executable is also available with `lake exe murphi` in packages
that depend on this one.

## Testing

The models in `tests/rumur`, and a copy of rumur's own test suite in
`tests/rumur-suite`, are checked in two ways:

* `tests/rumur/run.sh` checks rumur against the expectations in the headers of
  the models in `tests/rumur`.
* `lake test` runs all models through rumur and through the Lean semantics
  (differential testing), and builds the Lean tests in `MurphiTest`. Both must
  give the outcomes in the file `expected` of each directory: rumur's outcome,
  followed by an indented `lean` line with a reason where the semantics differs
  or cannot read the model yet. `lake test -- --update` rewrites rumur's outcomes
  from an actual run. For models with scalarsets, rumur's outcome is the one
  with `--symmetry-reduction off`, as the semantics has no symmetry reduction;
  rumur with symmetry reduction must then give the same result, with any number
  of states.

The copy of rumur's suite is of rumur commit `903a90cc` (the `.m` files of
`rumur/tests`, unchanged). `DIFFERENCES.md` lists the accepted differences from
rumur in how models are read and reported.

Both need a rumur executable, given by `RUMUR`, and a C compiler, given by `CC`
(default `cc`). By default they use a local copy of rumur built in `rumur/build`,
which you can set up with

```
git clone https://github.com/Smattr/rumur
cmake -S rumur -B rumur/build && cmake --build rumur/build
```

Without rumur, `lake test` only builds the Lean tests. These include a round
trip of the EDSL and the pretty printer (`MurphiTest/Roundtrip.lean`): every
model that the EDSL reads must read back as the same program after printing.
