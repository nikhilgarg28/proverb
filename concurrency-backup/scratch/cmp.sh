. /tmp/runs3/env.sh; export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin PROVERB_DAEMON_IDLE=0; cd /home/user/mx7
cargo build --manifest-path compiler/Cargo.toml -p proverb-driver -p xtask --bins 2>&1 | tail -2
for s in resolve instances erase types; do echo "== $s $(date -u +%T)"; compiler/target/debug/xtask lean-compare $s 2>&1 | tail -40; done; echo all done
