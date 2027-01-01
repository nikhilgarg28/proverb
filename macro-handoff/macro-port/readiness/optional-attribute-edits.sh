#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/optional-attribute-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::{Flag, Flags, ON as ENABLED, OFF};
use std::macros::{Struct, Impl};
macro fn show<S>(s: Struct<S>) -> Impl<S> {
    let mut code = 7u32;
    for f in s.fields {
        match f.attrs.get<Flag>() { Some(v) => { if v.on.unwrap_or(false) { code = 43u32; } }, None => {} }
    }
    `impl S { fn code() -> u32 { $code } }`
}
#[derive(show)]
struct User { #[attr(ENABLED)] x: u32 }
fn main() -> u32 { User::code() }
END
cat >initial <<'END'
#[derive(Copy, Literal)]
pub struct Flag { pub on: Option<bool> }
pub const ON: Flag = Flag { on: Some(true) };
pub const OFF: Flag = Flag { on: None };
pub struct Flags {}
impl Flags { pub const DEFAULT: Flag = ON; }
END
verify() {
    local label=$1 expected=$2 status=0
    "$BASELINE_DRIVER" run app --threads 1 >"$label.log" 2>&1 || status=$?
    echo "$label $status"
    if [[ $status != "$expected" ]]; then grep -A6 '^error' "$label.log" | head -28; exit 1; fi
}
cp initial tools/src/lib.prvb
cp client app/src/main.prvb
verify named 43
sed 's/attr(ENABLED)/attr(ENABLED)] #[attr(Flags::DEFAULT)/' client >app/src/main.prvb
verify duplicate 1
test "$(grep -c '^error' duplicate.log)" = 1
grep -Fx 'error[P0101]: x already has a Flag' duplicate.log
grep -F 'app/src/main.prvb:11:39' duplicate.log
cp client app/src/main.prvb
verify repaired 43
sed 's/attr(ENABLED)/attr(((Flags::DEFAULT)))/' client >app/src/main.prvb
verify associated 43
sed 's/Flag = ON;/Flag = OFF;/' initial >tools/src/lib.prvb
verify changed 7
sed 's/on: Some(true)/on: Some(false)/' initial >tools/src/lib.prvb
verify false_payload 7
cp initial tools/src/lib.prvb
verify true_payload 43
sed 's/on: Some(true)/on: None/' initial >tools/src/lib.prvb
verify absent_payload 7
sed 's/attr(ENABLED)/attr(Flag { on: Some(true) })/' client >app/src/main.prvb
verify literal 43
sed 's/attr(ENABLED)/attr(OFF)/' client >app/src/main.prvb
verify disabled 7
cp client app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
