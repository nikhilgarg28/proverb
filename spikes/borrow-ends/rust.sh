#!/bin/sh
# What rustc says of each case's Rust version: ok_ and gap_ are to be accepted.
# Usage: rust.sh RUSTC
cd "$(dirname "$0")/rust" || exit 1
out=$(mktemp -d)
for f in *.rs; do
    if "$1" --edition 2024 --emit=metadata --out-dir "$out" "$f" 2> "$out/err"; then
        echo "accepts $f"
    else
        echo "refuses $f $(grep -oE 'E0[0-9]+' "$out/err" | sort -u | tr '\n' ' ')"
    fi
done
