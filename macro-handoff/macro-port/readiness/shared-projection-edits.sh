#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/shared-projection-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::{Pair, through};
use std::macros::{Struct, Impl, Expr};
macro fn part(o: Pair) -> Expr<u32> {
    let n = through(&o);
    `$n`
}
macro fn sum<S>(s: Struct<S>, o: Pair) -> Impl<S> {
    let n = through(&o);
    `impl S { fn answer() -> u32 { $n } }`
}
#[derive(sum(values = [1u32, 10u32]))]
struct Row { x: u32 }
fn main() -> u32 {
    let pair = Pair { values: [4u32, 20u32] };
    Row::answer().wrapping_add(part!(values = [2u32, 13u32])).wrapping_add(through(&pair))
}
END
cat >initial <<'END'
#[derive(Copy, Literal)]
pub struct Pair { pub values: [u32; 2] }
fn read(p: &Pair) -> u32 { p.values[1usize] }
pub fn through(p: &Pair) -> u32 { read(&p) }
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
sed 's/1usize/0usize/' initial >tools/src/lib.prvb
verify change 7
sed 's/1usize/2usize/' initial >tools/src/lib.prvb
verify bounds 1
grep -F 'cannot prove that `p.values[2usize]` is in bounds' bounds.log
test "$(grep -c "^error" bounds.log)" = 1
grep -F "tools/src/lib.prvb:3:28" bounds.log
cp initial tools/src/lib.prvb
verify restored 43
