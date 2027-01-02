#!/bin/bash
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -1)
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb PROVERB_DAEMON_IDLE=0
$PROVERB check rv/two/z_enum100.prvb
timeout 300 python3 rv/live.py
