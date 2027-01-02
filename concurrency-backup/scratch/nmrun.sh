. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0 PROVERB_TRIAL_STATIC=1; P=/home/user/cells/compiler/target/debug/proverb
for x in "$@"; do echo "=== $x"; timeout 200 $P check $x/$x.prvb 2>&1 | grep -A11 "^error\|^Checked\|panicked" | head -${N:-13}; done
