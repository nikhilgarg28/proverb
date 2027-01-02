cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo run -q -p proverb-driver --bin proverb -- check ../litmus/ops-union/union-in-a-part.accept.prvb 2>&1 | tail -60
cargo run -q -p proverb-driver --bin proverb -- check ../litmus/ops-union/union-in-an-element-then-written.reject.prvb 2>&1 | tail -40
