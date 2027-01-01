#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/packet-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'EOF'
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
pub enum Packet<T> { Empty, Tag(T), Move(T, bool, u32) }
EOF
cat >caller <<'EOF'
use tools::Packet;
fn main() -> u32 {
    let first = Packet::Move(8u32, true, 6u32);
    let last = Packet::Move(8u32, true, 7u32);
    let tag = Packet::Tag(8u32);
    if first == first && !(first == last) && !(first == tag) { 43u32 } else { 0u32 }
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
sed 's/Move(T, bool, u32)/Move(T, bool, bool)/' initial >tools/src/lib.prvb
sed 's/6u32/true/;s/7u32/false/' caller >app/src/main.prvb
verify same_count 43
sed 's/6u32/true/;s/7u32/true/' caller >app/src/main.prvb
verify equal 0
sed 's/Move(T, bool, u32)/Move(T, bool)/' initial >tools/src/lib.prvb
sed 's/, 6u32//;s/, 7u32//' caller >app/src/main.prvb
verify removed 0
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify restored 43
