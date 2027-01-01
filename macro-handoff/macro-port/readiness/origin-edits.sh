#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/origin-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cd "$root"
cat >generated <<'END'
use std::macros::{Struct, Items, Expr};
macro fn width<S>(s: Struct<S>) -> Items {
    let n = s.fields.len();
    `const WIDTH: usize = $n;`
}
#[derive(width)]
struct A { x: u32, y: bool }
const ALIAS: usize = WIDTH;
macro fn as_number(n: usize) -> Expr<usize> { `$n` }
fn main() -> u32 { if as_number!(ALIAS) == 2usize {43u32} else {0u32} }
END
sed 's/#\[derive(width)\]/const WIDTH: usize = 2usize;/' generated >written
verify() {
    local label=$1 expected=$2 status=0
    "$BASELINE_DRIVER" run main.prvb --threads 1 >"$label.log" 2>&1 || status=$?
    echo "$label $status"
    if [[ $status != "$expected" ]]; then head -30 "$label.log"; exit 1; fi
    if [[ $expected == 1 ]]; then
        test "$(grep -c '^error' "$label.log")" = 1
        grep -Fx 'error[P0271]: an argument of a macro cannot name generated declaration `WIDTH`' "$label.log"
        grep -F 'main.prvb:10:34' "$label.log"
    fi
}
cp written main.prvb
verify written 43
cp generated main.prvb
verify generated 1
sed 's/as_number!(ALIAS)/ALIAS/' generated >main.prvb
verify runtime 43
cp generated main.prvb
verify regenerated 1
cp written main.prvb
verify restored 43
