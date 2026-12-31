#!/usr/bin/env bash
set -euo pipefail
here="$PWD/readable-c-verify"
trap 'rm -f "$here/proverb-after" "$here/proverb-before"' EXIT
gzip -dc "$here/proverb-before.gz" > "$here/proverb-before"
chmod +x "$here/proverb-before"
copy_driver() {
    manifest=$1
    destination=$2
    cargo build --manifest-path "$manifest" -p proverb-driver --message-format=json-render-diagnostics |
        python3 -c 'import json, shutil, sys
for line in sys.stdin:
    event = json.loads(line)
    if event.get("executable") and event["target"]["name"] == "proverb":
        shutil.copy2(event["executable"], sys.argv[1])
' "$destination"
    test -x "$destination"
}
export CARGO_TARGET_DIR="$PWD/compiler/target"
copy_driver compiler/Cargo.toml "$here/proverb-after"
if [ "${1:-}" = leveldb ]; then
    python3 "$here/compare.py" "$here/proverb-before" "$here/proverb-after" leveldb
    exit
fi
set +e
python3 "$here/compare.py" "$here/proverb-before" "$here/proverb-after" leveldb
leveldb=$?
python3 "$here/compare.py" "$here/proverb-before" "$here/proverb-after" corpus
corpus=$?
printf "C comparisons returned: LevelDB %s, corpus %s\n" "$leveldb" "$corpus"
test "$leveldb$corpus" = 00
