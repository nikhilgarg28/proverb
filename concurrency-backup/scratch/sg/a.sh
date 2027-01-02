. /tmp/runs3/env.sh
PROVERB_DAEMON_IDLE=0 timeout 100 /home/user/mu/compiler/target/debug/proverb check $1 2>&1 | grep -E "^error" -A4 | head -6
