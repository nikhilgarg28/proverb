cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
git -C .. ls-files >/dev/null 2>&1
cargo run -q -p proverb-driver --bin proverb -- fmt .. 2>&1 | tail -5
BLESS=1 cargo test -q -p proverb-driver --test elab_ui packages_check 2>&1 | tail -4
BLESS=1 cargo test -q -p proverb-testkit --test litmus_marks 2>&1 | tail -4
BLESS=1 cargo test -q -p proverb-types --test types packages_check 2>&1 | tail -4
