export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR=/tmp/w10/cache23; . /tmp/runs3/env.sh
cd /home/user/sk; timeout 280 /tmp/w10/bin15/proverb check --std std /tmp/w10/blk2/${2:-one}.prvb 2>&1 | grep -A9 "^error\|^Checked\|W000" | head -${1:-70}
