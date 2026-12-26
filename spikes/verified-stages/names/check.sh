#!/bin/sh
# Check the contracts before testing their generated implementation.
# Pass extra program paths relative to names/.
set -eu
cd "$(dirname "$0")"
export PROVERB_SYSROOT="${PROVERB_SYSROOT:-$(dirname "$(command -v proverb)")/proverb-sysroot}"
python3 broken.py
tmp=$(mktemp -d)
trap 'rm -f "$tmp/lookup.rs"; rmdir "$tmp"' EXIT
CARGO_TARGET_DIR="${GENERATOR_TARGET:-../rust/target}" cargo run --quiet --manifest-path ../rust/Cargo.toml -- rules.prvb > "$tmp/lookup.rs"
rustfmt --edition 2024 "$tmp/lookup.rs"
diff -u src/lookup.rs "$tmp/lookup.rs"
cargo test --release
cargo run --release -- --rename 200 every_rule.prvb
if [ "$#" -gt 0 ]; then
    cargo run --release -- "$@"
fi
