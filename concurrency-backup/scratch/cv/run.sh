. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
f=$1; b=$(basename $f .prvb); mkdir -p /tmp/w10/cvd/$b; cp $f /tmp/w10/cvd/$b/x.prvb
o=$(cd /tmp/w10/cvd/$b; /home/user/ct/compiler/target/debug/proverb check x.prvb 2>&1); echo "$b | $(echo "$o" | grep -E "^error|^Checked" | head -2 | cut -c1-150 | tr '\n' ';')"
