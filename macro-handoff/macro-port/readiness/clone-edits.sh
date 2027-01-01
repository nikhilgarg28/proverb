#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/clone-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >tools/src/lib.prvb <<'EOF'
pub struct Part { pub n: u32 }
impl Clone for Part {
    fn clone(&self) -> (r: Self) gives(@(r === self)) { Part { n: self.n } }
}
EOF
cat >app/src/main.prvb <<'EOF'
use tools::Part;
#[derive(Clone)] struct Pair { x: Part, y: Part }
#[derive(Clone)] struct Outer { pair: Pair, tag: u32 }
fn main() -> u32 {
    let p = Outer { pair: Pair { x: Part { n: 40u32 }, y: Part { n: 43u32 } }, tag: 42u32 };
    let q = p.clone();
    if q.pair.x.n == p.pair.x.n && q.tag == p.tag { q.pair.y.n } else { 1u32 }
}
EOF
cp tools/src/lib.prvb original
cp app/src/main.prvb client
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]];then head -28 "$label.log";exit 1;fi
    if [[ $rc == 1 ]];then
        grep '^error' "$label.log"
        grep -F "$3" "$label.log"
        grep -F "$4" "$label.log"
    fi
}
verify original 43
sed 's/43u32/45u32/' client >app/src/main.prvb
verify changed 45
head -1 original >tools/src/lib.prvb
verify missing 1 'requires `Clone`' 'app/src/main.prvb:2:'
cp original tools/src/lib.prvb
verify repaired 45
sed 's/x: Part, y: Part/y: Part, x: Part/' client >app/src/main.prvb
verify reordered 43
cp client app/src/main.prvb
verify restored 43
