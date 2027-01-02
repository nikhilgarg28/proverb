. /tmp/runs3/env.sh; cd /home/user/mu; PROVERB_DAEMON_IDLE=0 timeout 200 compiler/target/debug/proverb check $1 2>&1 | grep -E "^error|^Checked" -A9 | head -30
