. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
MU=/home/user/mu/compiler/target/debug/proverb
cd /tmp/w10/rv230
for f in "$@"; do echo "#### $f"; for b in c cranelift; do for p in dev release; do echo "-- $b $p"; timeout 200 $MU run $f.prvb --aot --backend $b --profile $p 2>&1 | head -12; echo "exit ${PIPESTATUS[0]}"; done; done; done
