#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed driver}"
: "${PROVERB_SYSROOT:?supply installed sysroot}"
driver=$BASELINE_DRIVER
root=$(mktemp -d "$TMPDIR/shape-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
cp -R /workspace/macro-port/readiness/441107048/probes/imported/{app,tools} "$root/"
cd "$root"
cat >tools/src/lib.prvb <<'EOF'
//~ exit 43
use std::macros::{Decl, Generics, Impl, Var, Expr};

pub trait Arity { fn arity(&self) -> usize; }
derive Arity using attach;

fn params<S>(s: Decl<S>) -> Generics {
    let mut out: Generics = ``;
    for p in s.generics { out = `$out $(p.name),`; }
    out
}

macro fn attach<S>(s: Decl<S>) -> Impl<S: Arity> {
    let gens = params(s);
    let me: Var<S> = Var::receiver();
    let n = match s.as_struct() {
        Some(record) => record.fields.len(),
        None => match s.as_enum() {
            Some(e) => if e.variants.len() == 2usize { 3usize } else { 4usize },
            None => 9usize,
        },
    };
    let body: Expr<usize> = `$n`;
    `impl<$gens> Arity for S { fn arity(&$me) -> usize { $body } }`
}


EOF
cat >initial <<'EOF'
use tools::Arity;
#[derive(Arity)]
struct Test<T> { x: T, y: bool }
fn main() -> u32 {
    let value = Test { x: 1u32, y: false };
    if value.arity() == 2usize { 43u32 } else { 0u32 }
}
EOF
verify() {
    local label=$1 expected=$2 rc=0
    "$driver" run app --threads 1 >"$label.log" 2>&1 ||rc=$?
    echo "$label $rc"
    if [[ $rc != "$expected" ]]; then head -25 "$label.log"; exit 1; fi
}
cp initial app/src/main.prvb
verify initial 43
sed 's/struct Test<T> { x: T, y: bool }/enum Test<T> { A(T), B(bool) }/;s/Test { x: 1u32, y: false }/Test::A(1u32)/' initial >app/src/main.prvb
verify enum 0
sed -i 's/== 2usize/== 3usize/' app/src/main.prvb
verify counted 43
sed -i 's/A(T), B(bool)/A(T), B(bool), C/' app/src/main.prvb
verify added 0
cp initial app/src/main.prvb
verify restored 43

