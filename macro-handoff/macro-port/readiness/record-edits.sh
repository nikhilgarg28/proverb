#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/record-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-record-helper.prvb
sed -n '2,9p' "$src" | sed 's/^macro fn/pub macro fn/' >tools/src/lib.prvb
{ echo 'use tools::boxed;';sed -n '11,$p' "$src"; } >app/src/main.prvb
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
sed 's/"Box"/"Wrap"/' initial >tools/src/lib.prvb
verify removed 1 'nothing named `PBox`' 'app/src/main.prvb:2:18'
sed 's/PBox/PWrap/g' caller >app/src/main.prvb
verify repaired 43
cp caller app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
