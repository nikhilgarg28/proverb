#!/bin/sh
# Builds the bridge of one Proverb package here, then runs the package.
#
#   run.sh words
#
# PROVERB names a `proverb` built with compiler.patch applied. It needs rustc's
# own libraries: `rustup component add rustc-dev llvm-tools`.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${BRIDGE_TARGET:-$here/bridge/target}
(cd "$here/bridge" && RUSTC_BOOTSTRAP=1 cargo build --quiet --target-dir "$out")
"$out/debug/rust-bridge" "$here/$1"
export LIBRARY_PATH="$here/$1/rust/lib"
"$PROVERB" run "$here/$1"
