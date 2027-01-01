#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/count-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-computed-count.prvb
sed -n '2,16p' "$src" | sed 's/^struct Rename/pub struct Rename/;s/{ to: u32 }/{ pub to: u32 }/;s/^macro fn/pub macro fn/;s/`impl S { fn/`impl S { pub fn/' >tools/src/lib.prvb
{ echo 'use tools::{Rename, keys};';sed -n '18,$p' "$src"; } >app/src/main.prvb
cp tools/src/lib.prvb initial
cp app/src/main.prvb caller
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]];then head -24 "$label.log";exit 1;fi
    if [[ $rc == 1 ]];then
        [[ $(grep -c '^error' "$label.log") == 1 ]]
        grep -F "$3" "$label.log"
        grep -F "$4" "$label.log"
    fi
}
verify original 43
sed 's/43u32,/21u32,/' initial >tools/src/lib.prvb
verify same_count 21
sed 's/43u32,/43u32, 19u32,/;s/wrapping_add(1usize)/wrapping_add(2usize)/' initial >tools/src/lib.prvb
verify changed_count 1 'expected `[u32; 3]`, found `[u32; 4]`' 'app/src/main.prvb:5:30'
sed 's/-> \[u32; 3\]/-> [u32; 4]/;s/{ keys\[2\] }/{ keys[3] }/' caller >app/src/main.prvb
verify repaired 19
cp caller app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
