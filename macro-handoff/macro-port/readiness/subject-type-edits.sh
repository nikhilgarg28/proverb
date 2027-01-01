#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/subject-type-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-subject-type.prvb
sed -n '2,7p' "$src" | sed 's/^macro fn/pub macro fn/' >tools/src/lib.prvb
{ echo 'use tools::containers;';sed -n '9,$p' "$src"; } >app/src/main.prvb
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
sed 's/"Pair"/"Twin"/' initial >tools/src/lib.prvb
verify removed 1 'nothing named `QPair`' 'app/src/main.prvb:11:13'
sed 's/QPair/QTwin/g' caller >app/src/main.prvb
verify repaired 43
cp caller app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
