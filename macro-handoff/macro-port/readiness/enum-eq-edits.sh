#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/enum-eq-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'EOF'
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
pub enum Tag { A, B, C, D }
EOF
cat >caller <<'EOF'
use tools::Tag;
fn main() -> u32 {
    let a = Tag::A;
    let b = Tag::B;
    let d = Tag::D;
    if a == a && !(a == b) && b == b && !(d == b) && d == d { 43u32 } else { 0u32 }
}
EOF
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -25 "$label.log"; exit 1; fi
}
verify initial 43
sed 's/A, B, C, D/D, A, B, C/' initial >tools/src/lib.prvb
verify reordered 43
sed 's/A, B, C, D/D, A, B/' initial >tools/src/lib.prvb
verify removed 43
sed 's/A, B, C, D/D, A, B, C, E/' initial >tools/src/lib.prvb
sed 's/Tag::A/Tag::E/' caller >app/src/main.prvb
verify added 43
sed 's/Tag::A/Tag::B/' caller >app/src/main.prvb
verify changed 0
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify restored 43
