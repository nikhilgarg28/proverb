cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo test -q -p proverb-fmt -p proverb-syntax --no-fail-fast 2>&1 | grep 'test result\|FAILED\|panicked\|^error' -A6
cargo clippy -q -p proverb-fmt --all-targets -- -D warnings 2>&1 | grep -A12 '^error'
cargo fmt --all --check | head
