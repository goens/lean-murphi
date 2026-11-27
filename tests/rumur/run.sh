#!/usr/bin/env bash
# Run Murphi models through rumur and check the expectations in their header
# comments, following the conventions of rumur's own test suite:
#   -- rumur_flags: ['--flag', 'value']    extra flags for rumur
#   -- rumur_exit_code: N                  expected exit code of rumur (default 0)
#   -- checker_exit_code: N                expected exit code of the checker (default 0)
#   -- checker_output: re.compile(r'RE')   RE (grep -E) must match the checker output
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

if [ $# -eq 0 ]; then set -- "$dir"/*.m; fi

pass=0
fail=0
for test in "$@"; do
  name=$(basename "$test" .m)
  mapfile -t flags < <(header rumur_flags "$test" | grep -o "'[^']*'" | tr -d "'")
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
    log="$tmp/$name.cc"
    if ! "$CC" "${cflags[@]}" "$tmp/$name.c" -o "$tmp/$name" -lpthread >"$log" 2>&1; then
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
