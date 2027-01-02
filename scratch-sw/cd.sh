cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo build -q -p proverb-driver --bin proverb 2>/dev/null
cargo test -q -p proverb-driver --test build_commands --no-fail-fast -- no_body_of_the > ../scratch-sw/cd.out 2>&1
tail -5 ../scratch-sw/cd.out
