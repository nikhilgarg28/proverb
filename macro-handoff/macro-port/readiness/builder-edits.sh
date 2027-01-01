#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/builder-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cd "$root"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-record-selectors.prvb
sed '/^#\[derive(builder)/,$d;1d;s/^macro fn/pub macro fn/' "$src" >initial
{ echo 'use tools::builder;'; sed -n '/^#\[derive(builder)/,$p' "$src"; } >caller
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
sed 's/next.$slot = Some(v);/next.$slot = None;/' initial >tools/src/lib.prvb
verify changed 2
sed 's/"with_"/"put_"/' initial >tools/src/lib.prvb
verify removed 1 'has no method `with_ok`' 'app/src/main.prvb:6:24'
sed 's/with_/put_/g;s/43u32/47u32/' caller >app/src/main.prvb
verify repaired 47
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify restored 43
