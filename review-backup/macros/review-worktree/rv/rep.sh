#!/bin/bash
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -1)
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb PROVERB_DAEMON_IDLE=0
for i in 1 2 3; do echo "live2 $i"; timeout 100 python3 rv/live2.py | grep "add fn"; echo "live $i"; timeout 100 python3 rv/live.py | grep "add fn"; done
