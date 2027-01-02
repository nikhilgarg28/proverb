cd /home/user/mu; . /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
unset PVX; for f in "$@"; do echo "== $f"; mkdir -p /tmp/w10/lk/d/$f; cp /tmp/w10/lk/$f.prvb /tmp/w10/lk/d/$f/; timeout 200 compiler/target/debug/proverb check --std $PWD/std /tmp/w10/lk/d/$f/$f.prvb 2>&1 | head -${N:-24}; done
