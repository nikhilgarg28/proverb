#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/proof-parameter-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::{Choose, attach};
#[derive(attach)]
struct P { x: u32 }
fn main() -> u32 {
    let p = P { x: 3u32 };
    p.pick(true, false, _)
}
END
cat >initial <<'END'
//~ exit 43
use std::macros::{Struct, Impl};
pub trait Choose {
    fn pick(&self, x: bool, y: bool, h: @(x)) -> u32;
}
pub macro fn attach<S>(_s: Struct<S>) -> Impl<S: Choose> {
    `impl Choose for S {
        fn pick(&self, a: bool, b: bool, k: @(a)) -> u32 {
            let q: @(a) = k;
            if b { 7u32 } else { $(43u32) }
        }
    }`
}
END
verify() {
    local label=$1 expected=$2 status=0
    "$BASELINE_DRIVER" run app --threads 1 >"$label.log" 2>&1 || status=$?
    echo "$label $status"
    if [[ $status != "$expected" ]]; then grep -A6 '^error' "$label.log" | head -28; exit 1; fi
}
cp initial tools/src/lib.prvb
cp client app/src/main.prvb
verify initial 43
sed 's/@(x)/@(y)/g;s/@(a)/@(b)/g' initial >tools/src/lib.prvb
verify obligation 1
grep -F 'error[P0312]' obligation.log
test "$(grep -c '^error' obligation.log)" = 1
grep -F 'app/src/main.prvb:6:5' obligation.log
sed 's/true, false/false, true/' client >app/src/main.prvb
verify repaired 7
sed 's/7u32/9u32/' tools/src/lib.prvb >next
cp next tools/src/lib.prvb
verify body 9
cp initial tools/src/lib.prvb
verify obligation_restored 1
grep -F 'error[P0312]' obligation_restored.log
test "$(grep -c '^error' obligation_restored.log)" = 1
grep -F 'app/src/main.prvb:6:5' obligation_restored.log
cp client app/src/main.prvb
verify restored 43
