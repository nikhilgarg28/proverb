#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/generic-eq-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'EOF'
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
pub struct Pair<A, B> { pub x: A, pub y: B }
EOF
cat >caller <<'EOF'
use tools::Pair;
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Row<T> { value: Pair<T, bool>, next: u32 }
fn main() -> u32 {
    let a = Row { value: Pair { x: 1u32, y: true }, next: 3u32 };
    let b = Row { value: Pair { x: 1u32, y: false }, next: 3u32 };
    let c = Row { value: Pair { x: 2u32, y: true }, next: 3u32 };
    let d = Row { value: Pair { x: 1u32, y: true }, next: 4u32 };
    if a == a && !(a == b) && !(a == c) && !(a == d) { 43u32 } else { 0u32 }
}
EOF
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -25 "$label.log"; exit 1; fi
    if [[ $rc == 1 ]]; then
        [[ $(grep -c '^error' "$label.log") == 1 ]]
        grep -F 'required by macro `attach`' "$label.log"
        grep -F '3 | #[derive(Model(derive(PartialEquiv)), PartialEq)]' "$label.log"
        grep -F '|                                       --------- requested here' "$label.log"
        grep -F "$3" "$label.log"
        grep -F "$4" "$label.log"
    fi
}
verify initial 43
sed 's/y: false/y: true/' caller >app/src/main.prvb
verify same 0
cp caller app/src/main.prvb
sed 's/, PartialEq//;' initial >tools/src/lib.prvb
verify removed 1 'error[P0271]: field `value` requires `PartialEq`' "main.prvb:4:17"
cp initial tools/src/lib.prvb
verify restored 43

