. /tmp/runs3/env.sh; cd /home/user/m9; export CARGO_INCREMENTAL=0
nice cargo build --manifest-path compiler/Cargo.toml -p proverb-driver -p xtask --bins 2>&1 | tail -3
compiler/target/debug/xtask check 2>&1 | tail -30
compiler/target/debug/xtask pr-check --base origin/claude/shared-statics 2>&1 | tail -30
nice cargo clippy --manifest-path compiler/Cargo.toml --workspace --all-targets -- -D warnings 2>&1 | tail -30
echo done
