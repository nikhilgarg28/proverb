#!/usr/bin/env bash
set -euo pipefail
root="$PWD"
source_file="$root/compiler/crates/syntax/src/tree.rs"
harness="$root/.enclosing-bench"
cp "$source_file" "$harness/candidate.rs"
trap 'cp "$harness/candidate.rs" "$source_file"; rm "$harness/candidate.rs"' EXIT
host=$(rustc -vV | sed -n 's/^host: //p')
cd compiler
export CARGO_TARGET_DIR="$PWD/target"
for version in baseline candidate; do
    if [[ $version == baseline ]]; then cp "$harness/baseline.rs" "$source_file"; else cp "$harness/candidate.rs" "$source_file"; fi
    echo "$version"
    cargo --config "target.$host.runner=\"$harness/measure.py\"" run --release --locked -p proverb-driver
done
