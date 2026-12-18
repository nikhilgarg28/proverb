#!/bin/bash
# Invoke from this directory after cargo build --release --locked -p proverb-driver
# Pass Proverb's compiler/target/release as argument 1. Use a clean build directory.
set -eu
args=()
if test -d "$1/deps"; then args+=(-L "dependency=$1/deps"); fi
while read -r dir; do args+=(-L "dependency=$dir"); done < <(find "$1" -type d -name out -printf '%p\n' | sort -u)
for name in proverb_store proverb_core proverb_sysroot proverb_elab postcard; do
  args+=(--extern "$name=$(find "$1" -name "lib$name-*.rlib" -print -quit)")
done
rustc --edition 2024 -O sysroot.rs "${args[@]}" -o loadbench
echo terms,prelude,extends,decode,before_freeze,freeze,layer,admission,kernel_ok
for i in {1..11}; do ./loadbench "$1/proverb-sysroot/std-64-le.core"; done
