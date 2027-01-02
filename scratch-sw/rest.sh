cd compiler; export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo test -q -p proverb-driver --test build_commands --no-fail-fast -- packages_reach 2>&1 | grep -v '^warning' | tail -60
cargo test -q -p proverb-types --test types --no-fail-fast -- litmus 2>&1 | tail -30
cargo xtask check 2>&1 | grep -v '^warning' | tail -8 | cut -c1-300
cargo xtask pr-check > ../scratch-sw/prc.out 2>&1
grep -v 'decided example changed\|package example' ../scratch-sw/prc.out | grep -v '^warning' | cut -c1-300 | tail
