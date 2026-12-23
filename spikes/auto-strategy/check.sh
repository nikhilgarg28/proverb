#!/bin/sh
# Check every example with the compiler of this branch, then the broken ones.
#
#     ./check.sh <proverb>
set -e
cd "$(dirname "$0")"
"$1" check resolver.prvb # the first run also checks std
for file in *.prvb; do
    start=$(date +%s%N)
    "$1" check "$file"
    echo "    in $((($(date +%s%N) - start) / 1000000)) ms"
done
python3 broken.py "$1"
