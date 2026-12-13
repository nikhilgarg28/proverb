#!/bin/bash
# Run from studies/mapped-ir with PROVERB set to an absolute driver path.
set -euo pipefail
: "${PROVERB:?supply an absolute path to a matching release driver}"
test -x "$PROVERB"
out=$(mktemp -d)
echo "Writing disposable fixtures to $out"
SAMPLES=0 cargo run --release --locked -- "$out"
for name in flat normalmix full750; do
    echo "$name"
    file="$out/$name"
    python3 oracle/emit.py "$file.pir" > "$file.c"
    python3 oracle/compare.py "$file.pir" > "$file-check.c"
    (cd "$file" && "$PROVERB" build --threads 1 --emit obj -o dev.o)
    nm "$file/dev.o" | awk '$3 ~ /^pv_f[0-9]+$/{print $3}' > "$file.syms"
    objcopy --globalize-symbols="$file.syms" "$file/dev.o" "$file.o"
    gcc -O0 "$file.c" "$file-check.c" "$file.o" -o "$file-check"
    "$file-check"
done
