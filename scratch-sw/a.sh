cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo build -q -p proverb-types 2>&1 | grep -A9 "^error" | head -60
for f in ../scratch-sw/*.prvb; do echo "== $f"; cargo run -q -p proverb-driver -- check $f 2>&1 | grep -v "^warning: \|^  *|$" | head -150; done
for f in a c; do cargo run -q -p proverb-driver -- run ../scratch-sw/$f.prvb 2>&1 | tail -1; echo "run $?"; done
