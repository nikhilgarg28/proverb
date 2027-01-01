#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/callback-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
dest="$root/imported";mkdir -p "$dest";cd "$dest";cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} .
src=/workspace/scratch/macro-placed-fields/compiler/crates/testkit/tests/source-runs/macro-captured-field.prvb
sed -n '2,16p' "$src" |sed 's/^struct Rename/pub struct Rename/;s/{ to: u32 }/{ pub to: u32 }/;s/^macro fn/pub macro fn/;s/`fn /`pub fn /' >tools/src/lib.prvb
{ echo 'use tools::{Rename, getters};';sed -n '18,$p' "$src"; } >app/src/main.prvb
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
sed 's/of("id")/of("key")/' initial >tools/src/lib.prvb
verify renamed 1 'error[P0203]: `User` has no method `get_id`' 'app/src/main.prvb:11:10'
sed 's/u.get_id()/u.get_key()/' caller >app/src/main.prvb
verify repaired 43
sed 's/\[f\] |r|/|r|/' initial >tools/src/lib.prvb
verify capture 1 'error[P0209]: this closure has not captured `f`' 'tools/src/lib.prvb:10:64'
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify restored 43

