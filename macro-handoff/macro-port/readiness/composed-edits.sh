#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/composed-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cd "$root"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-composed-impl.prvb
sed '/^#\[derive(mirror)/,$d;1d;s/^trait Same/pub trait Same/;s/^macro fn/pub macro fn/' "$src" >initial
{ echo 'use tools::{mirror, Same};'; sed -n '/^#\[derive(mirror)/,$p' "$src"; } >caller
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -24 "$label.log"; exit 1; fi
    if [[ $rc == 1 ]]; then
        [[ $(grep -c '^error' "$label.log") == 1 ]]
        grep -F "$3" "$label.log"
        grep -F "$4" "$label.log"
    fi
}

verify original 43
sed 's/let mut $ok = true;/let mut $ok = false;/' initial >tools/src/lib.prvb
verify changed 0
cp initial tools/src/lib.prvb
verify restored 43
sed '/^fn main()/,$d;s/tag: u32/tag: Opaque/;1a struct Opaque { raw: u64 }
' caller >app/src/main.prvb
echo 'fn main() -> u32 { 43u32 }' >>app/src/main.prvb
verify missing 1 'Opaque does not implement Same' 'field `tag` of `PMirror`'
sed 's/{ $fields }/{ only: u32 }/' initial >tools/src/lib.prvb
verify independent 43
cp caller app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
