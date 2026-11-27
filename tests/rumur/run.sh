#!/usr/bin/env bash
# Run Murphi models through rumur and check the expectations in their header
# comments, following the conventions of rumur's own test suite:
#   -- rumur_flags: ['--flag', 'value']    extra flags for rumur
#   -- rumur_exit_code: N                  expected exit code of rumur (default 0)
#   -- checker_exit_code: N                expected exit code of the checker (default 0)
#   -- checker_output: re.compile(r'RE')   RE (grep -E) must match the checker output
# and, specific to this suite:
#   -- rumur_pure: ['f', 'g']              functions rumur considers side-effect free
#   -- rumur_impure: ['h']                 functions rumur does not
#   -- lean_expect: <kind> <reason>        an expected difference between rumur
#                                          and the Lean semantics (see `lake test`)
# Rumur's purity analysis (`Function::is_pure`) is visible in the generated C,
# where it marks pure functions `__attribute__((pure))`. It does so only for
# functions with a simple return type, so only those can be tested.
#
# Usage: tests/rumur/run.sh [test.m ...]   (default: all tests in this directory)
# Environment: RUMUR (rumur binary), CC (C compiler).

set -u

dir=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$dir/../.." && pwd)
RUMUR=${RUMUR:-$root/rumur/build/rumur/rumur}
CC=${CC:-cc}
cflags=(-std=c11 -march=native -O3 -fwhole-program -mcx16)

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

header() { sed -n "s/^-- $1: *//p" "$2" | head -n 1; }
names() { header "$1" "$2" | grep -o "'[^']*'" | tr -d "'"; }

# Print the first mismatch between the purity headers of $1 and the C file $2.
purity_errors() {
  local f
  for f in $(names rumur_pure "$1"); do
    grep -qF "static __attribute__((pure)) value_t ru_$f(" "$2" ||
      { echo "$f is not marked pure"; return; }
  done
  for f in $(names rumur_impure "$1"); do
    grep -qF "static value_t ru_$f(" "$2" ||
      { echo "$f is marked pure (or is not a function with a simple return type)"; return; }
  done
}

if [ $# -eq 0 ]; then set -- "$dir"/*.m; fi

pass=0
fail=0
for test in "$@"; do
  name=$(basename "$test" .m)
  mapfile -t flags < <(names rumur_flags "$test")
  want_rumur=$(header rumur_exit_code "$test")
  want_checker=$(header checker_exit_code "$test")
  want_output=$(header checker_output "$test" | sed -n "s/^re\.compile(r'\(.*\)')$/\1/p")
  log="$tmp/$name.rumur"
  error=""

  "$RUMUR" "${flags[@]}" "$test" --output "$tmp/$name.c" >"$log" 2>&1
  got=$?
  if [ "$got" -ne "${want_rumur:-0}" ]; then
    error="rumur exited with $got, expected ${want_rumur:-0}"
  elif [ "$got" -eq 0 ]; then
    error=$(purity_errors "$test" "$tmp/$name.c")
    log="$tmp/$name.cc"
    if [ -n "$error" ]; then
      log=/dev/null
    elif ! "$CC" "${cflags[@]}" "$tmp/$name.c" -o "$tmp/$name" -lpthread >"$log" 2>&1; then
      error="C compilation failed"
    else
      log="$tmp/$name.out"
      "$tmp/$name" >"$log" 2>&1
      got=$?
      if [ "$got" -ne "${want_checker:-0}" ]; then
        error="checker exited with $got, expected ${want_checker:-0}"
      elif [ -n "$want_output" ] && ! grep -qE "$want_output" "$log"; then
        error="checker output does not match /$want_output/"
      fi
    fi
  fi

  if [ -z "$error" ]; then
    echo "PASS $name"
    pass=$((pass + 1))
  else
    echo "FAIL $name: $error"
    grep -v '^\s*$' "$log" | head -n 5 | sed 's/^/    /'
    fail=$((fail + 1))
  fi
done

echo "$pass passed, $fail failed"
[ "$fail" -eq 0 ]
