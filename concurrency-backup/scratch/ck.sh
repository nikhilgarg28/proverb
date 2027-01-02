cd /home/user/mx7; export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR=/tmp/w10/cache4
timeout 400 ${2:-/tmp/w10/bin2/proverb} check --std std /tmp/w10/try/try-lock.prvb 2>&1 | grep -v ^warn | cut -c1-200 | head -${1:-50}
