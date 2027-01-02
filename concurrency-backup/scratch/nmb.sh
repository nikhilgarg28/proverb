. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0 PROVERB_TRIAL_STATIC=1; P=/home/user/cells/compiler/target/debug/proverb; f=$1
for b in cranelift c llvm; do for p in dev release; do timeout 200 $P build $f --no-cache --backend $b --profile $p -o /tmp/w10/nm/out.$b.$p 2>&1 | grep -A7 ^error; /tmp/w10/nm/out.$b.$p; echo "$b $p $?"; done; done
