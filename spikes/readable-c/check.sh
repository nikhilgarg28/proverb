#!/bin/bash
# Builds LevelDB's Proverb files as C both ways and compares what they compute.
#   check.sh <proverb built with compiler.patch> <package> <work folder> [release|dev]
set -eu
here=$(cd "$(dirname "$0")" && pwd); proverb=$1; package=$2; work=$3; profile=${4:-release}
export PROVERB_DAEMON_IDLE=0
rm -rf "$work/readable"; mkdir -p "$work"
"$proverb" build "$package" --profile "$profile" --no-cache --backend c --emit header -o "$work/leveldb.h" >/dev/null
PROVERB_C_NAMES="$work/names.json" "$proverb" build "$package" --profile "$profile" --no-cache --backend c --emit c -o "$work/program.c" >/dev/null
python3 "$here/readable.py" "$work/program.c" "$work/names.json" "$work/readable" "$package"
flags="-std=c11 -Wno-everything -I$work -I$work/readable"
files=$(find "$work/readable" -name '*.c')
cc $flags -O2 "$work/program.c" "$here/tests/leveldb.c" -o "$work/usual" &
cc $flags -O2 $files "$here/tests/leveldb.c" -o "$work/new" &
cc $flags -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $files "$here/tests/leveldb.c" -o "$work/watched" &
wait
for one in usual new watched; do echo "$one: $("$work/$one" 2>&1 | head -20)"; done
[ "$("$work/usual")" = "$("$work/new")" ] && [ "$("$work/new")" = "$("$work/watched")" ]
"$work/new" | grep -q ^right
wc -l "$work/program.c" $files $(find "$work/readable" -name '*.h') | tail -1
