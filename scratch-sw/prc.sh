cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo test -q -p proverb-fmt -p proverb-syntax 2>&1 | grep 'test result\|FAILED\|panicked'
cargo test -q -p proverb-driver --test fmt 2>&1 | tail -4
cargo clippy -q --workspace --all-targets -- -D warnings 2>&1 | grep -A12 '^error' | head -40
cargo fmt --all --check | head
cargo xtask pr-check > ../scratch-sw/prc.out 2>&1
grep -v 'decided example changed\|package example' ../scratch-sw/prc.out | grep -v '^warning' | cut -c1-300 | tail -40
