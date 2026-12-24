#!/bin/bash
# Invoke from this directory after cargo build --release --locked -p proverb-driver
# Pass Proverb's compiler/target/release as argument 1. Use a clean build directory.
set -eu
args=()
if test -d "$1/deps"; then args+=(-L "dependency=$1/deps"); fi
while read -r dir; do args+=(-L "dependency=$dir"); done < <(find "$1" -type d -name out -printf '%p\n' | sort -u)
for name in proverb_types proverb_target proverb_resolve; do
  args+=(--extern "$name=$(find "$1" -name "lib$name-*.rlib" -print -quit)")
done
rustc --edition 2024 -O prefix.rs "${args[@]}" -o prefix
./prefix
