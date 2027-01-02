bash scratch-sw/fmt-bless.sh
(cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo clippy -q --workspace --all-targets -- -D warnings 2>&1 | grep -A12 '^error' | head -40
cargo test -q -p proverb-driver --test chapter13_rejections 2>&1 | tail -12
cargo test -q -p proverb-driver --test build_commands packages_reach 2>&1 | tail -12
cargo test -q -p proverb-types 2>&1 | tail -30)
