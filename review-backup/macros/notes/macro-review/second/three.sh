#!/bin/bash
cd "$(dirname "$0")/.."
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -2)
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb PROVERB_DAEMON_IDLE=0
one(){ f=$1; s=$(date +%s%N); o=$(timeout 60 $PROVERB run "$f" 2>&1); r=$?; e=$(( ($(date +%s%N)-s)/1000000 )); echo "##### $(basename $f) exit $r ${e}ms"; echo "$o" | grep -v "^ *Finished\|^ *Compiling\|^warning\|^Built" | head -7; }
export -f one
ls "$@" | xargs -P3 -I{} bash -c 'one {}'
