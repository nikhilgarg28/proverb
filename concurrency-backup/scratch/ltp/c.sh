. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd /home/user/mu; timeout 250 compiler/target/debug/proverb check --std /tmp/w10/lt /tmp/w10/ltp/t.prvb 2>&1 | head -${N:-60}
