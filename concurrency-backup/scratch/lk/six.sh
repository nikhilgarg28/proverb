# six.sh <name>: run /tmp/w10/lk/<name>.prvb on three backends, two profiles
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
for x in cranelift:dev cranelift:release c:dev c:release llvm:dev llvm:release; do (b=${x%:*}; p=${x#*:}; d=/tmp/w10/lk/r/$1-$b-$p; mkdir -p $d; cp /tmp/w10/lk/$1.prvb $d/; timeout 200 /home/user/mu/compiler/target/debug/proverb run $d/$1.prvb --aot --backend $b --profile $p > $d/out 2>&1; echo "$b $p exit $?" >> $d/out); [ $x = cranelift:dev ] || echo; done > /dev/null
head -${N:-14} /tmp/w10/lk/r/$1-cranelift-dev/out; for d in /tmp/w10/lk/r/$1-*; do tail -1 $d/out; done
