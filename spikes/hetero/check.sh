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
  lean -o "$build/$path.olean" "$path.lean" > "$build/$m.log" || { cat "$build/$m.log"; exit 1; }
  if grep -E 'sorry|error:' "$build/$m.log"; then exit 1; fi
  echo "checked $m"
done
for m in Bridge Ledger Places Protocol Containers Live EndToEnd Surface Checks TypedWrite; do
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean" | tee "$build/$m.log"
  if grep -E 'sorryAx' "$build/$m.log"; then exit 1; fi
done
# Negative controls. Check that the specific theorem fails, not just the process.
mutate() {
  local file=$1 edit=$2 target=$3
  sed "$edit" "$file.lean" > "$build/Bad.lean"
  local line
  line=$(grep -nE "^(@\[simp\] )?theorem $target " "$file.lean" | cut -d: -f1)
  if lean "$build/Bad.lean" > "$build/errors"; then echo "mutation survived: $target"; exit 1; fi
  awk -F: -v n="$line" '$2>=n && $2<=n+14 && /error/ {found=1} END {exit !found}' "$build/errors" || { cat "$build/errors"; exit 1; }
  echo "rejected mutation: $file ($target)"
}
mutate Checks 's/primary.byte b ≠ backup.byte (code b)/primary.byte b ≠ primary.byte b/' different_encoding
mutate Checks 's/¬ vs.copyable (pack ticket p).2/¬ vs.copyable (pack primary p.bit).2/' noCopy
mutate Protocol 's/ (bad : y ≠ code b)/ (bad : y = code b)/' reject_partial
mutate Live 's/fun p => \[p\]/fun _ => []/' ticket_owns
mutate Protocol 's/(code p.bit)))) := by/(code (!p.bit))))) := by/' openClose
