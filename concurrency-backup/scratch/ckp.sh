export PROVERB_DAEMON_IDLE=0; . /tmp/runs3/env.sh
timeout 280 /home/user/cp/compiler/target/debug/proverb check --std /home/user/cp/std "$@" 2>&1 | head -${N:-60}
