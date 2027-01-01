#!/usr/bin/env bash
set -eu
: "${BASELINE_DRIVER:?supply installed trial driver}"
: "${PROVERB_SYSROOT:?supply installed trial sysroot}"
inputs="$(cd "$(dirname "$0")" && pwd)/e0101ddc5/runtime750"
root=$(mktemp -d "${TMPDIR:-/tmp}/combined.XXXXXXXX")
echo "$root"
cd "$root"
export PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
step=0
check() {
    step=$((step+1))
    cp "$inputs/$1.prvb" main.prvb
    rc=0
    "$BASELINE_DRIVER" run --threads 1 main.prvb >"$step.log" 2>&1 || rc=$?
    echo "$1 $rc"
    test "$rc" = "$2"
    if test "$#" = 4; then
        test "$(grep -c '^error' "$step.log")" = 1
        grep -F "error[$3]" "$step.log"
        grep -F "main.prvb:$4" "$step.log"
    else
        ! grep -q '^error' "$step.log" || exit 1
    fi
}
check clone 43
check flip 0
check same 0
check order 43
check edit 47
check bad 1 P0312 10:1
check clone 43
check remove 1 P0203 19:15
check base 43
check remove-law 1 P0203 12:29
check clone 43
