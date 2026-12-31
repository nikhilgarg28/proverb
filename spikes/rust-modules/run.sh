#!/bin/sh
# Builds the tool, then swaps a module in copies of three crates and runs their
# tests. Nothing in the repository changes.
#
#   run.sh mutual | fmt | unify
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$repo/target/rust-modules}"
# one place for each, since test programs keep the path they were built at
work=$CARGO_TARGET_DIR/copy-$1
rm -rf "$work"
mkdir -p "$work"
cargo build --quiet --manifest-path "$here/tool/Cargo.toml"
tool=$CARGO_TARGET_DIR/debug/to-rust
# prints the results, and keeps what the failed tests said
run_tests() {
    cargo test --quiet --no-fail-fast $tests >"$work/log" 2>&1 || true
    grep -E "^test result|^error|FAILED$" "$work/log"
    sed -n '/^---- /,/^failures:/p' "$work/log" | sed 's/ ([0-9]*) panicked/ panicked/' >"$work/$1"
}
case $1 in
mutual)
    cp -R "$here/mutual" "$work/mutual"
    python3 "$here/swap.py" "$tool" "$work/mutual/Cargo.toml" "depth=$here/mutual/depth.prvb"
    cat "$work/mutual/src/depth.rs"
    cargo test --quiet --manifest-path "$work/mutual/Cargo.toml"
    ;;
fmt | unify)
    # the formatter's tests read the whole repository
    (cd "$repo" && tar -cf - --exclude ./.git --exclude ./target \
        --exclude ./compiler/target --exclude ./spikes/rust-modules/tool/target .) | tar -xf - -C "$work"
    cd "$work/compiler"
    # older than the swapped file of the last run, which cargo has built
    find "crates/$1" -name '*.rs' -exec touch {} +
    if [ "$1" = fmt ]; then
        module=commas
        tests="-p proverb-fmt"
    else
        module=flow
        # `proverb-types` is what uses it
        tests="-p proverb-unify -p proverb-types"
    fi
    echo "== the tests before"
    run_tests before
    [ "$1" = fmt ] || python3 "$here/unify.py" crates/unify
    python3 "$here/swap.py" "$tool" "crates/$1/Cargo.toml" "$module=$here/$module.prvb"
    cat "crates/$1/src/$module.rs"
    echo "== the tests after"
    run_tests after
    # a test that failed before must fail in the same way, and no other
    diff "$work/before" "$work/after" && echo "== the same failures, or none"
    ;;
esac
