#!/usr/bin/env bash
# Reproduce the spike: generate the bridge, build, and run every check and benchmark.
# Needs the compiler built in compiler/target/release with compiler.patch applied (see README).
set -euo pipefail
cd "$(dirname "$0")"
P=../../compiler/target/release/proverb
lib=$(python3 bridgegen.py bridge.toml)            # generate + cargo build; prints the shim archive
export PROVERB_SPIKE_LINK="$lib"
for be in c cranelift; do
  $P build app --bin check --backend $be -o target/check_$be >/dev/null
  echo "== check ($be)"; target/check_$be
done
echo "== valgrind"; valgrind -q --leak-check=full --error-exitcode=9 target/check_cranelift >/dev/null && echo "no leaks, no errors"
for b in abort_len abort_panic; do
  $P build app --bin $b --backend cranelift -o target/$b >/dev/null
  echo "== $b (expect abort, exit 134)"; set +e; RUST_BACKTRACE=0 target/$b; echo "exit=$?"; set -e
done
for b in reject_leak reject_forge; do
  echo "== $b (expect a compile error)"; ! $P check app --bin $b 2>&1 | grep -m1 '^error'
done
for mode in "cranelift dev" "c release"; do
  set -- $mode
  $P build app --bin bench --backend $1 --profile $2 -o target/bench_$1_$2 >/dev/null
  echo "== bench ($1, $2)"; target/bench_$1_$2
done
