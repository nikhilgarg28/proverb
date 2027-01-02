cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo test -q -p proverb-driver --no-fail-fast -- closures_ direct_capture callback_loans package closure chapter13_live what_a_closure fungib needs 2>&1 | tail -400
