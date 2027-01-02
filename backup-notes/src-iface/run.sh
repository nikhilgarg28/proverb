cd compiler && cargo build -q -p proverb-driver 2>&1 | grep ^error
B=$(ls -t $(find target -name proverb -type f -perm -u+x) | head -1)
for f in ../scratch-src/*.prvb; do echo "=== $f"; timeout 60 $B run $f > /tmp/o.$$ 2>&1; X=$?; head -${H:-24} /tmp/o.$$; echo "exit $X"; done
