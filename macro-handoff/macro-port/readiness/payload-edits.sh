#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/payload-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >initial <<'EOF'
//~ exit 43
use std::macros::{Enum, Impl, Arms, Expr};

trait Score { fn score(&self) -> u32; }
impl Score for u32 { fn score(&self) -> u32 { self } }
struct Record { enabled: bool }
impl Score for Record { fn score(&self) -> u32 { if self.enabled { 1u32 } else { 0u32 } } }

trait Read { fn value(&self) -> u32; }
macro fn read<S>(e: Enum<S>) -> Impl<S: Read> {
    let mut arms: Arms = ``;
    for v in e.variants {
        let b = v.bind();
        match b.fields.get(0usize) {
            None => { arms += `$(b.pat) => 0u32,`; }
            Some(x) => {
                let g: Some<|T: ?Discard + Score| -> Expr<T>> = x.require();
                arms += `$(b.pat) => $g.score(),`;
            }
        }
    }
    `impl Read for S { fn value(&self) -> u32 { match self { $arms } } }`
}

#[derive(read)]
enum Test { Unit, Left(u32), Right(Record) }
fn main() -> u32 {
    let left = Test::Left(42u32);
    let right = Test::Right(Record { enabled: true });
    left.value().wrapping_add(right.value())
}
EOF
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -25 "$label.log"; exit 1; fi
}
echo 'pub struct Unused {}' >tools/src/lib.prvb
cp initial app/src/main.prvb
verify initial 43
sed 's/Right(Record)/Right(u32)/;s/Right(Record { enabled: true })/Right(2u32)/' initial >app/src/main.prvb
verify changed 44
sed 's/Right(Record)/Right(u8)/;s/Right(Record { enabled: true })/Right(2u8)/' initial >app/src/main.prvb
verify missing 1
grep -F 'error[P0271]: field `Right.0` requires `Score`' missing.log
grep -F 'main.prvb:26:30' missing.log
cp initial app/src/main.prvb
verify restored 43
