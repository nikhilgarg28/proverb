#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/generator-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'END'
use std::macros::{Fn, Name};
pub macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
pub fn source(a: u32) -> u32 { a.wrapping_add(1u32) }
END
cat >client <<'END'
use tools::{source as input, forward};
fn main() -> u32 { other(42u32) }
forward!("other", input);
END
verify() {
    local label=$1 expected=$2 status=0
    "$BASELINE_DRIVER" run app --threads 1 >"$label.log" 2>&1 || status=$?
    echo "$label $status"
    if [[ $status != "$expected" ]]; then head -28 "$label.log"; exit 1; fi
    if [[ $expected == 1 ]]; then
        test "$(grep -c '^error' "$label.log")" = 1
        grep -Fx "$3" "$label.log"
        grep -F "app/src/main.prvb:2:$4" "$label.log"
    fi
}
cp initial tools/src/lib.prvb
cp client app/src/main.prvb
verify initial 43
sed 's/add(1u32)/add(3u32)/' initial >tools/src/lib.prvb
verify body 45
sed 's/"other"/"next"/' client >app/src/main.prvb
verify removed 1 'error[P0100]: nothing named `other` is in scope' 20
sed 's/other/next/g' client >app/src/main.prvb
verify renamed 45
sed 's/source(a: u32)/source(a: u32, b: u32)/;s/add(1u32)/add(b)/' initial >tools/src/lib.prvb
sed 's/other/next/g;s/42u32/42u32, 5u32/' client >app/src/main.prvb
verify signature 47
sed 's/other/next/g;s/42u32/42u32, true/' client >app/src/main.prvb
verify wrong_type 1 'error[P0200]: expected `u32`, found `bool`' 32
cp initial tools/src/lib.prvb
cp client app/src/main.prvb
verify restored 43
