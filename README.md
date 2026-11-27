# lean-murphi
An embedding of the Murphi model checking language into Lean, with a
denotational semantics aligned with [rumur](https://github.com/Smattr/rumur).

## Testing

The models in `tests/rumur` are checked in two ways:

* `tests/rumur/run.sh` checks rumur against the expectations in their headers.
* `lake test` compares the Lean semantics with rumur on each of them
  (differential testing), and builds the Lean tests in `MurphiTest`.

Both need a rumur executable, given by `RUMUR`, and a C compiler, given by `CC`
(default `cc`). By default they use a local copy of rumur built in `rumur/build`,
which you can set up with

```
git clone https://github.com/Smattr/rumur
cmake -S rumur -B rumur/build && cmake --build rumur/build
```

Without rumur, `lake test` only builds the Lean tests.
