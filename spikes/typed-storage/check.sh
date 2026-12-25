#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/Proverb/Machine"
export LEAN_PATH="$build"
lean --version
for m in Bytes Charter Mem Corp Place Heap HeapOps; do
  path=Proverb/Machine/$m
  lean -R ../hetero -o "$build/$path.olean" "../hetero/$path.lean" > "$build/$m.log" || { cat "$build/$m.log"; exit 1; }
  if grep -E 'sorry|error:' "$build/$m.log"; then exit 1; fi
  echo "checked $m"
done
for m in Spike Witness Boundary Cast; do
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean" | tee "$build/$m.log"
  if grep -E 'sorryAx' "$build/$m.log"; then exit 1; fi
done
# Negative controls. Check that the specific theorem fails, not just the process.
mutate() {
  local file=$1 edit=$2 target=$3
  sed "$edit" "$file.lean" > "$build/Bad.lean"
  local line
  line=$(grep -n "^theorem $target " "$file.lean" | cut -d: -f1)
  if lean "$build/Bad.lean" > "$build/errors"; then echo "mutation survived: $target"; exit 1; fi
  awk -F: -v n="$line" '$2>=n && $2<=n+6 && /error/ {found=1} END {exit !found}' "$build/errors" || { cat "$build/errors"; exit 1; }
  echo "rejected mutation: $target"
}
mutate Cast 's/if b = 1 then/if b = 2 then/' invalid_bit
mutate Spike 's/fun b => \[(b.block,pack d b.slot)\]/fun _ => []/' nested
mutate Spike 's/(i,pack d x) :: cells d (i+1)/(i,pack d x) :: cells d (i+2)/' range_split
