cd compiler
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo run -q -p xtask -- move-references 2>&1 | grep -v "^warning" | cut -c1-300 | tail -45
MOVE_ANYWAY=1 cargo run -q -p xtask -- move-references --write 2>&1 | grep -v "^warning" | cut -c1-300 | tail -45
cargo run -q -p xtask -- move-references --std --write 2>&1 | grep -v "^warning" | cut -c1-300 | tail -45
