cd compiler && cargo build -q -p proverb-driver 2>&1 | tail -3
B=$(find target -name proverb -type f -perm -u+x | head -1); echo "bin $B"
for f in ../scratch-sig/*.prvb; do echo "=== $f"; timeout 60 $B run $f 2>&1 | head -14; echo "exit ${PIPESTATUS[0]}"; done
