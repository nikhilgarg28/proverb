#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/fixed-array-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::BASE;
//~ exit 43
use std::macros::{Struct, Impl, Expr};
#[derive(Copy, Literal)]
struct Values { pair: [u32; 2], more: Option<[u32; 2]> }
macro fn part(o: Values) -> Expr<u32> {
    let x = o.pair[1usize];
    let y = match o.more { Some(extra) => extra[0usize], None => 0u32 };
    `$(x.wrapping_add(y))`
}
macro fn sum<S>(s: Struct<S>, o: Values) -> Impl<S> {
    let mut n = o.pair[1usize];
    for f in s.fields {
        match f.attrs.get<Values>() {
            Some(v) => { n = n.wrapping_add(v.pair[0usize]); },
            None => {}
        }
    }
    `impl S { fn answer() -> u32 { $n } }`
}
#[derive(sum(pair = BASE))]
struct Row {
    #[attr(Values { pair: [5u32; 2], more: None })] x: u32,
}
fn main() -> u32 {
    Row::answer().wrapping_add(part!(pair = [8u32; 2], more = [20u32, 7u32]))
}
END
cat >initial <<'END'
pub const BASE: [u32; 2] = [3u32, 10u32];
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
sed 's/10u32/12u32/' initial >tools/src/lib.prvb
verify named_element 45
sed 's/5u32; 2/7u32; 2/' client >app/src/main.prvb
verify attr_repeat 47
sed 's/20u32, 7u32/25u32, 7u32/' client >app/src/main.prvb
verify optional_element 50
sed 's/, more = \[20u32, 7u32\]//' client >app/src/main.prvb
verify omitted 25
sed 's/pair = BASE/pair = [3u32]/' client >app/src/main.prvb
verify bad_length 1
test "$(grep -c '^error' bad_length.log)" = 1
grep -Fx 'error[P0200]: expected `[u32; 2]`, found `[u32; 1]`' bad_length.log
grep -F 'app/src/main.prvb:21:21' bad_length.log
cp client app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
