#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/attribute-source-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >app/src/main.prvb <<'END'
use tools::VISIBLE;
use std::macros::{Struct, Impl};
#[derive(Copy, Literal)]
struct Flag { on: bool }
macro fn show<S>(s: Struct<S>) -> Impl<S> {
    let mut result = 7u32;
    for f in s.fields {
        if f.attrs.get<Flag>().map(|v| v.on).unwrap_or(false) { result = 43u32; }
    }
    `impl S { fn result() -> u32 { $result } }`
}
#[derive(show)]
struct User { #[attr(Flag { on: VISIBLE })] x: u32 }
fn main() -> u32 { User::result() }
END
verify() {
    local label=$1 value=$2 expected=$3 status=0
    cat >tools/src/lib.prvb <<END
use std::mem::size_of as bytes;
const INNER: bool = $value;
pub const VISIBLE: bool = INNER;
END
    "$BASELINE_DRIVER" run app --threads 1 >"$label.log" 2>&1 || status=$?
    echo "$label $status"
    if [[ $status != "$expected" ]]; then head -28 "$label.log"; exit 1; fi
    if [[ $expected == 1 ]]; then
        test "$(grep -c '^error' "$label.log")" = 1
        grep -Fx 'error[P0271]: a field attribute does not use size_of' "$label.log"
        grep -F 'app/src/main.prvb:13:22' "$label.log"
    fi
}
verify initial true 43
verify changed false 7
verify hidden 'true || bytes<u32>() == 0usize' 1
verify restored true 43
