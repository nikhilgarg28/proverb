. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
MU=/home/user/mu/compiler/target/debug/proverb; MAIN=/home/user/cells/compiler/target/debug/proverb
cd /tmp/w10/rv230
for f in "$@"; do echo "#### $f"; for b in MU MAIN; do echo "-- $b"; timeout 100 ${!b} check $f.prvb 2>&1 | head -${LINES_MAX:-9}; done; done
