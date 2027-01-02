export PROVERB_DAEMON_IDLE=0; . /tmp/runs3/env.sh
timeout 280 /home/user/cells/compiler/target/debug/proverb check --std /home/user/cells/std "$@" 2>&1 | head -${N:-60}
