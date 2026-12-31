#!/bin/sh
# Builds the two tools, then tests crates that have Proverb modules, with plain
# cargo. The crates of the compiler are copies: nothing in the repository
# changes.
#
#   run.sh small      the four small crates here
#   run.sh mistakes   seven mistakes that have to be refused
#   run.sh fmt        the compiler's formatter, with two modules in Proverb
#   run.sh unify      proverb-unify, with `flow` in Proverb
#
# It needs rustc's own libraries: `rustup component add rustc-dev llvm-tools`.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
out=${CARGO_TARGET_DIR:-$repo/target/rust-modules}
unset CARGO_TARGET_DIR
work=$out/work-$1
rm -rf "$work"
mkdir -p "$work"
cargo build --quiet --manifest-path "$here/tool/Cargo.toml" --target-dir "$out/tool"
(cd "$here/embed" && RUSTC_BOOTSTRAP=1 cargo build --quiet --target-dir "$out/embed")
# this is all that cargo has to know
export RUSTC_WRAPPER="$out/embed/debug/proverb-rustc"
export TO_RUST="$out/tool/debug/to-rust"
export PROVERB_TIMES=1
case $1 in
small)
    for crate in mutual borrow bounds panics; do
        cp -R "$here/$crate" "$work/$crate"
    done
    mv "$work/mutual/depth.prvb" "$work/mutual/src"
    for crate in mutual borrow bounds panics; do
        cargo test --quiet --manifest-path "$work/$crate/Cargo.toml" --target-dir "$out/$crate"
    done
    ;;
mistakes)
    python3 "$here/mistakes.py" "$work"
    ;;
fmt | unify)
    # the formatter's tests read the whole repository
    (cd "$repo" && tar -cf - --exclude ./.git --exclude ./target \
        --exclude ./compiler/target --exclude './spikes/*/target' \
        --exclude './spikes/rust-modules/*/target' .) | tar -xf - -C "$work"
    cd "$work/compiler"
    src=crates/$1/src
    if [ "$1" = fmt ]; then
        rm "$src/commas.rs" "$src/document.rs"
        cp "$here/commas.prvb" "$here/document.prvb" "$here/layout.rs" "$src"
        echo "mod layout;" >>"$src/lib.rs"
    else
        python3 "$here/unify.py" crates/unify
        rm "$src/flow.rs"
        cp "$here/flow.prvb" "$src"
    fi
    cargo test -p "proverb-$1" --target-dir "$out/compiler"
    ;;
*)
    echo "run.sh small | mistakes | fmt | unify" >&2
    exit 2
    ;;
esac
