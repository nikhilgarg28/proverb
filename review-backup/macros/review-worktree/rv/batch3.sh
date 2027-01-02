#!/bin/bash
bash rv/run.sh rv/two/a01*.prvb rv/two/a02*.prvb rv/two/a08*.prvb rv/two/d01c.prvb
export PROVERB=${CARGO_TARGET_DIR:-$PWD/compiler/target}/release/proverb
python3 rv/big_enum.py
