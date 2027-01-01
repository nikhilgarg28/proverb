#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/clone-payload-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'END'
pub struct Part { pub n: u32 }
impl Clone for Part {
    fn clone(&self) -> (r: Self) gives(@(r === self)) { Part { n: self.n } }
}
#[derive(Model, Clone)]
pub enum Packet { Empty, Pair(Part, Part) }
END
cat >caller <<'END'
use tools::{Packet, Part};
fn main() -> u32 {
    let p = Packet::Pair(Part { n: 7u32 }, Part { n: 43u32 });
    match p.clone() {
        Packet::Pair(a, b) => if a.n == 7u32 { b.n } else { 1u32 },
        _ => 0u32,
    }
}
END
cp initial tools/src/lib.prvb
cp caller app/src/main.prvb
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -25 "$label.log"; exit 1; fi
}
verify initial 43
sed 's/Empty, Pair(Part, Part)/Pair(Part, Part), Empty/' initial >tools/src/lib.prvb
verify reordered 43
sed 's/Pair(Part, Part)/Pair(Part, Part, bool)/' initial >tools/src/lib.prvb
sed 's/43u32 });/45u32 }, true);/;s/a, b)/a, b, flag)/;s/if a.n/if flag \&\& a.n/' caller >app/src/main.prvb
verify extended 45
sed '2,4d' initial >tools/src/lib.prvb
cp caller app/src/main.prvb
verify missing 1
grep -Fx 'error[P0271]: field `Pair.0` requires `Clone`' missing.log
grep -Fx 'error[P0271]: field `Pair.1` requires `Clone`' missing.log
test "$(grep -c '^error' missing.log)" = 2
test "$(grep -Fc 'tools/src/lib.prvb:3:26' missing.log)" = 2
cp initial tools/src/lib.prvb
verify restored 43
