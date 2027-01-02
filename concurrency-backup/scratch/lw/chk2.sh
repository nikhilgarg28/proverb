. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd /home/user/cells
timeout 280 compiler/target/debug/proverb ${3:-check} --std std ${4} 2>&1 | grep -E "^error|^Checked" -A${1:-9} | head -${2:-60}
