# run a program on the three backends with this std
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd "$(dirname $1)"
for b in cranelift c llvm; do timeout 90 /home/user/cells/compiler/target/debug/proverb run --std /home/user/cells/std --backend $b $(basename $1) 2>&1 | grep -v "^Built" | head -${N:-12}; echo "$b exit ${PIPESTATUS[0]}"; done
