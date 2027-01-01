#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/tuple-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-tuple-sequence.prvb
sed -n "2,/^fn main/{ /^fn main/!p; }" "$src" |sed "s/^macro fn/pub macro fn/" >tools/src/lib.prvb
{ echo "use tools::digits;";sed -n '/^fn main/,$p' "$src"; } >app/src/main.prvb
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
sed 's/10u32/11u32/' initial >tools/src/lib.prvb
# The literal check would otherwise return the sentinel on a changed base.
sed -i 's/34u32/37u32/' app/src/main.prvb
verify base11 47
cp initial tools/src/lib.prvb
sed -i 's/37u32/34u32/' app/src/main.prvb
verify restored 43
sed 's/false }, $x,/false }, $x, true,/' initial >tools/src/lib.prvb
verify arity 43
cp initial tools/src/lib.prvb
verify repaired 43
