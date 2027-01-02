cd compiler
B="cargo run -q -p proverb-driver --bin proverb --"
go() { echo "##### $1"; cargo build -q -p proverb-driver 2>&1 | grep ^error; X=$(ls -t $(find target -name proverb -type f -perm -u+x) | head -1); for f in ../scratch-src/*.prvb; do echo "=== $f"; $X run $f > o.txt 2>&1; c=$?; head -5 o.txt; echo "exit $c"; done; }
go fixed
cp crates/core/src/chapter13/check.rs keep.rs
sed -i 's/if t.interface.any_var(st, &|_| true)/if false/' crates/core/src/chapter13/check.rs; grep -c 'if false {' crates/core/src/chapter13/check.rs
go before
mv keep.rs crates/core/src/chapter13/check.rs; rm -f o.txt
