#!/bin/bash
cd "$(dirname "$0")/.."
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -2)
P=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb
export PROVERB=$P
python3 rv/live.py || tail -5 /tmp/perf/live*/err; python3 rv/big_enum.py
