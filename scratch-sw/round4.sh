cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
for t in union-in-a-part.accept union-in-an-element-then-written.reject; do cargo run -q -p proverb-driver --bin proverb -- check ../litmus/ops-union/$t.prvb 2>&1 | grep -A6 '^error'; done
cargo test -q -p proverb-driver --test build_commands --no-fail-fast -- closure no_body_of_the 2>&1 | tail -90
cargo test -q -p proverb-testkit --test user_scopes 2>&1 | tail -15
cargo test -q -p proverb-elab 2>&1 | grep -v '^running\|^$' | tail -40
