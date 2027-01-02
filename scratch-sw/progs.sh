cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo fmt --all
cargo clippy -q -p proverb-types -p proverb-syntax -p xtask --all-targets 2>&1 | head -80
cargo test -q -p proverb-types --test prefix_star 2>&1 | grep "^test result\|^error\|panicked" -A9 | head -60
cargo test -q -p proverb-driver --test constants --no-fail-fast 2>&1 | tail -60 | cut -c1-400
cargo test -q -p proverb-driver --test build_commands deref 2>&1 | tail -120 | cut -c1-600
cargo run -q -p xtask -- check 2>&1 | tail -150 | cut -c1-300
cargo test -q -p proverb-testkit --no-fail-fast --test source_execution --test std_refusals 2>&1 | tail -120 | cut -c1-260
