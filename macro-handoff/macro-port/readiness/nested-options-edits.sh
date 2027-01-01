#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/nested-options-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::{Offset, Style, STEP, NORMAL};
//~ exit 43
use std::macros::{Struct, Impl, Expr};
#[derive(Copy, Literal)]
struct Config { style: Style }
fn value(c: &Config) -> u32 {
    let n = c.style.base.z;
    let d = match c.style.base.delta { Some(x) => x, None => 0u32 };
    let m = match c.style.extra { Some(v) => v.a, None => 0u32 };
    n.wrapping_add(d).wrapping_add(m)
}
macro fn part(o: Config) -> Expr<u32> {
    let n = value(&o);
    `$n`
}
macro fn sum<S>(s: Struct<S>, o: Config) -> Impl<S> {
    let mut n = value(&o);
    for f in s.fields {
        match f.attrs.get<Config>() {
            Some(v) => { n = n.wrapping_add(value(&v)); },
            None => {}
        }
    }
    `impl S { fn answer() -> u32 { $n } }`
}
#[derive(sum(style = NORMAL))]
struct Row {
    #[attr(Config { style: Style { base: STEP, extra: Some(STEP) } })] x: u32,
}
fn main() -> u32 {
    Row::answer().wrapping_add(part!(style = Style {
        extra: None, base: Offset { delta: None, z: 10u32, a: 1u32 }
    }))
}
END
cat >initial <<'END'
#[derive(Copy, Literal)]
pub struct Offset { pub z: u32, pub a: u32, pub delta: Option<u32> }
#[derive(Copy, Literal)]
pub struct Style { pub base: Offset, pub extra: Option<Offset> }
pub const STEP: Offset = Offset { a: 3u32, delta: Some(5u32), z: 10u32 };
pub const NORMAL: Style = Style { extra: None, base: STEP };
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
sed 's/pub z: u32, pub a: u32/pub a: u32, pub z: u32/' initial >tools/src/lib.prvb
verify reordered 43
sed 's/Some(5u32)/Some(6u32)/' initial >tools/src/lib.prvb
verify changed 45
sed 's/extra: Some(STEP)/extra: None/' client >app/src/main.prvb
verify omitted 42
sed 's/Some(5u32)/None/' initial >tools/src/lib.prvb
verify nested_none 30
cp client app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
