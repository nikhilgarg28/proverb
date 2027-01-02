. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd /tmp/w10
timeout 300 /home/user/mx7/compiler/target/debug/proverb check --std $1 /home/user/mx7/compiler/crates/testkit/tests/source-runs/mutex-lock.prvb 2>&1 | grep -v "^warn" | head -6
