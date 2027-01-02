(cd lean; lake build reference 2>&1 | grep -a "^error\|^Build\|Some req" -A12 | head -60)
cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
for b in 64 32; do cargo xtask lean-compare types --pointer-bits $b --changed ../scratch-sw/changed.txt 2>&1 | grep -v "Compiling\|Finished\|Running\|^warning" | tail -150 | cut -c1-260; done
