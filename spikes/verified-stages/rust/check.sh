#!/bin/sh
# Generates the Rust of both programs, compares it with the committed
# copy, and runs the resolver against a direct reading of its
# specification, with and without optimization (without it, Rust also checks
# the arithmetic the proofs say cannot overflow).
#
#   rust/check.sh [folder for cargo's output]
set -eu
cd "$(dirname "$0")"
target=${1:-target}
cargo build --quiet --release --target-dir "$target"
for name in scopes small; do
    "$target/release/to-rust" "../stage/$name.prvb" > "$target/$name.rs"
    rustfmt --edition 2024 "$target/$name.rs"
    diff "$target/$name.rs" "generated/$name.rs"
done
rustc --edition 2024 -A warnings -O -o "$target/brute" brute.rs
rustc --edition 2024 -A warnings -o "$target/brute-checked" brute.rs
"$target/brute" 7
"$target/brute-checked" 7
