. /tmp/runs3/env.sh
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR=/tmp/w10/cv
timeout 100 /tmp/w10/bin6/proverb check --std /tmp/w10/stdv /tmp/w10/blk2/$1.prvb 2>&1 | grep -A6 "^error\|^Check" | head -${2:-9}
