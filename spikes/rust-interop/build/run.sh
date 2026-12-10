#!/usr/bin/env bash
# Reproduce the build-integration experiments (README.md). Needs cargo, a C compiler, binutils.
set -euo pipefail
cd "$(dirname "$0")"
t() { local s=$(date +%s.%N); "$@" >/dev/null 2>&1; printf '%.1fs\n' "$(echo "$(date +%s.%N) - $s" | bc)"; }
NL="-lgcc_s -lutil -lrt -lpthread -lm -ldl -lc"

echo "== R1 feature additivity"; python3 features.py "${TMPDIR:-/tmp}/pv-features" | grep -v '^ '

echo "== R2 one staticlib, linked by us"
(cd link/shim_a && cargo rustc -q --release --crate-type staticlib -- --print native-static-libs 2>&1 | grep native-static-libs || true)
cc -O2 link/main.c link/shim_a/target/release/libshim_a.a $NL -o link/app && link/app
set +e; RUST_BACKTRACE=0 link/app panic >/dev/null 2>&1; echo "panic -> exit $?"; set -e

echo "== R3 two staticlibs"
(cd link/shim_b && cargo build -q --release)
cc -O2 -DWITH_B link/main.c link/shim_a/target/release/libshim_a.a link/shim_b/target/release/libshim_b.a $NL -o link/app2 && echo "links"
echo "duplicate global functions: $(nm link/shim_a/target/release/libshim_a.a link/shim_b/target/release/libshim_b.a 2>/dev/null | awk '$2=="T"{print $3}' | sort | uniq -d | wc -l)"

echo "== R4 layout probe, read from the object file"
(cd probe && cargo build -q --release)
python3 probe/read.py probe/target/release/liblayout_probe.a Uuid NaiveDate 'DateTime<Utc>' Regex 'IndexMap<u32,u64>' 'Option<NonZeroU64>' '(u8, u128)'

echo "== R5 lazy shim: rustc errors mapped to Proverb spans"
(cd diag && python3 gen.py 1 >/dev/null && python3 gen.py 1 && python3 gen.py)

echo "== R6 costs"
echo '#[no_mangle] pub extern "C" fn pv_touch() -> u32 { 1 }' >> link/shim_a/src/lib.rs
echo "shim rebuild, deps cached, thin LTO: $(cd link/shim_a && t cargo build --release)"
sed -i '/pv_touch/d' link/shim_a/src/lib.rs

echo "== R7 shim as a shared library, freestanding entry (as Proverb's startup object)"
(cd link/shim_a && cargo rustc -q --release --crate-type cdylib)
L=$PWD/link/shim_a/target/release
gcc -O2 -nostdlib -nostartfiles -fno-stack-protector -fPIE -pie link/freestanding.c -L$L -lshim_a -Wl,-rpath,$L -o link/app_dyn
link/app_dyn; set +e; RUST_BACKTRACE=0 link/app_dyn panic >/dev/null 2>&1; echo "panic -> exit $?"; set -e
echo "dynamic relocations in the program: $(readelf -rW link/app_dyn | awk '$3 ~ /R_X86/{print $3}' | sort | uniq -c | tr -s ' ')"
