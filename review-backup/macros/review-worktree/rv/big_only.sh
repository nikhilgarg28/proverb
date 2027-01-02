#!/bin/bash
(cd compiler && cargo build --release -p proverb-driver 2>&1 | tail -1)
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb
python3 rv/big_enum.py
$PROVERB test --help | head -20
