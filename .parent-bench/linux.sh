#!/usr/bin/env bash
set -euo pipefail
root="$PWD"
harness="$root/.parent-bench"
source="$root/compiler/crates/syntax/src/tree.rs"
cp "$source" "$harness/followup.rs"
trap 'cp "$harness/followup.rs" "$source"; rm -f "$harness/followup.rs"; rm -rf "$harness/main" "$harness/1166"' EXIT
cd compiler
host=$(rustc -vV | sed -n 's/^host: //p')
for item in main 1166; do
    if [[ $item == main ]]; then cp "$harness/main.rs" "$source"; else cp "$harness/pr1166.rs" "$source"; fi
    echo "Building $item"
    cargo build --release --locked -p proverb-driver
    mkdir -p "$harness/$item"
    cp target/release/proverb "$harness/$item/"
done
cp "$harness/followup.rs" "$source"
cargo --config "target.$host.runner=\"$harness/measure.py\"" run --release --locked -p proverb-driver
