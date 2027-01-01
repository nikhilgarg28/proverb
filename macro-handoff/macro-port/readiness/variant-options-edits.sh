#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
root=$(mktemp -d "$TMPDIR/variant-options-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >client <<'END'
use tools::{Case, DEFAULT};
//~ exit 43
use std::macros::{Struct, Impl, Expr};
#[derive(Copy, Literal)]
struct Style { primary: Case, alternate: Option<Case> }
fn points(s: &Style) -> u32 {
    let n = match s.primary { Case::Snake => 1u32, Case::Camel => 10u32 };
    let extra = match s.alternate {
        Some(c) => match c { Case::Camel => 20u32, Case::Snake => 2u32 },
        None => 0u32,
    };
    n.wrapping_add(extra)
}
macro fn score(o: Style) -> Expr<u32> {
    let n = points(&o);
    `$n`
}
macro fn collect<S>(s: Struct<S>, o: Style) -> Impl<S> {
    let mut n = points(&o);
    for f in s.fields {
        match f.attrs.get<Style>() {
            Some(style) => { n = n.wrapping_add(points(&style)); },
            None => {}
        }
    }
    `impl S { fn answer() -> u32 { $n } }`
}
#[derive(collect(alternate = Case::Snake, primary = DEFAULT))]
struct Row {
    #[attr(Style { primary: Case::Snake, alternate: Some(Case::Camel) })] x: u32,
}
fn main() -> u32 {
    Row::answer().wrapping_add(score!(primary = DEFAULT))
}
END
cat >initial <<'END'
#[derive(Copy, Literal)]
pub enum Case { Snake, Camel }
pub const DEFAULT: Case = Case::Camel;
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
sed 's/Snake, Camel/Camel, Snake/' initial >tools/src/lib.prvb
verify reordered 43
sed 's/Case::Camel;/Case::Snake;/' initial >tools/src/lib.prvb
verify changed 25
sed 's/alternate = Case::Snake, //' client >app/src/main.prvb
verify omitted 23
sed 's/Some(Case::Camel)/None/;s/alternate = Case::Snake, //' client >app/src/main.prvb
verify no_attribute_payload 3
cp client app/src/main.prvb
cp initial tools/src/lib.prvb
verify restored 43
