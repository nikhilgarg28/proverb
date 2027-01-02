#!/bin/bash
bash rv/three.sh rv/three/*.prvb rv/one/m*.prvb rv/two/a*.prvb rv/two/d*.prvb
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb PROVERB_DAEMON_IDLE=0
echo "=== enums"; timeout 120 python3 rv/enum2.py
echo "=== edits"; timeout 60 python3 rv/live2.py | grep "add fn"; timeout 60 python3 rv/live.py | grep "add"
