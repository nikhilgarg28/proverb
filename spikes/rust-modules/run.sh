#!/bin/sh
# Builds the tool, then swaps a module in copies of two crates and runs their
# tests. Nothing in the repository changes.
#
#   run.sh mutual | fmt
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$repo/target/rust-modules}"
cargo build --quiet --manifest-path "$here/tool/Cargo.toml"
tool=$CARGO_TARGET_DIR/debug/to-rust
case $1 in
mutual)
    cp -R "$here/mutual" "$work/mutual"
    python3 "$here/swap.py" "$tool" "$work/mutual/Cargo.toml" "depth=$here/mutual/depth.prvb"
    cat "$work/mutual/src/depth.rs"
    cargo test --quiet --manifest-path "$work/mutual/Cargo.toml"
    ;;
fmt)
    # the formatter's tests read the whole repository
    (cd "$repo" && tar -cf - --exclude ./.git --exclude target .) | tar -xf - -C "$work"
    cd "$work/compiler"
    echo "== the tests before"
    cargo test --quiet -p proverb-fmt
    python3 "$here/swap.py" "$tool" "$work/compiler/crates/fmt/Cargo.toml" "commas=$here/commas.prvb"
    cat crates/fmt/src/commas.rs
    echo "== the tests after"
    cargo test --quiet -p proverb-fmt
    ;;
esac
