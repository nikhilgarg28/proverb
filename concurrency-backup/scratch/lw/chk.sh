. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd /home/user/mu
timeout 280 compiler/target/debug/proverb ${3:-check} --std std ${4:-/tmp/w10/lw/a.prvb} 2>&1 | grep -E "^error" -A${1:-9} | head -${2:-60}
