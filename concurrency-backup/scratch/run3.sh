. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
P=/home/user/mx7/compiler/target/debug/proverb; S=/home/user/mx7/compiler/crates/testkit/tests/source-runs; O=/tmp/w10/run
one(){ b=$1; f=$2; mkdir -p $O/$b; cp $S/$f.prvb $O/$b/; if timeout 100 $P build --backend $b --profile release -o $O/$b/$f $O/$b/$f.prvb >$O/$b/$f.log 2>&1; then timeout 60 $O/$b/$f; echo "$b $f exit $?"; else echo "$b $f BUILD failed"; head -9 $O/$b/$f.log; fi; }
all(){ for f in mutex-lock mutex-many-threads; do one $1 $f; done; }
all cranelift & all c & all llvm & wait
