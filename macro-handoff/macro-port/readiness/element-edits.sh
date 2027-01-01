#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/element-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-element-list.prvb
sed -n "2,14p" "$src" |sed "s/^macro fn/pub macro fn/" >tools/src/lib.prvb
{ echo "use tools::collect;";sed -n '16,$p' "$src"; } >app/src/main.prvb
cp tools/src/lib.prvb initial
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
sed 's/3u32, $x,/3u32, false,/' initial >tools/src/lib.prvb
verify wrong 1 'element 2 of the fragment does not match the array element type' 'app/src/main.prvb:3:13'
cp initial tools/src/lib.prvb
verify restored 43
sed 's/3u32, $x,/$x,/' initial >tools/src/lib.prvb
verify short 1 'expected 6 array elements, found 3' 'app/src/main.prvb:3:13'
cp initial tools/src/lib.prvb
verify repaired 43
