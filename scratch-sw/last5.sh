cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo test -q -p proverb-driver --test chapter13_runs failed_guards 2>&1 | tail -5
cargo test -q -p proverb-testkit --test source_execution guarded_ticket 2>&1 | tail -5
cargo test -q -p xtask generated_workloads 2>&1 | tail -15
cargo fmt --all --check | head -20
cargo xtask pr-check 2>&1 | grep -v '^warning' | tail -60 | cut -c1-240
