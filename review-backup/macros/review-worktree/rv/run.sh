#!/bin/bash
# usage: run.sh files...   (inside the Linux machine)
cd "$(dirname "$0")/.."
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -2)
P=$PWD/${CARGO_TARGET_DIR:-compiler/target}/release/proverb
[ -x "$P" ] || P=${CARGO_TARGET_DIR}/release/proverb
export PROVERB_DAEMON_IDLE=0
for f in "$@"; do echo "##### $f"; timeout 60 $P run "$f" 2>&1 | grep -v "^ *Finished\|^ *Compiling" | head -${LINES_MAX:-14}; echo "exit ${PIPESTATUS[0]}"; done
