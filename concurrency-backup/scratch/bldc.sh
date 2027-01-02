. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
go(){ d=/tmp/w10/s_$1_$2; mkdir -p $d; cp /tmp/w10/cell/$2.prvb $d/; rm -rf $d/std; cp -r /home/user/sk/std $d/std; PROVERB_CACHE_DIR=/tmp/w10/c2_$1 timeout 500 /tmp/w10/bin20c/proverb build --std $d/std --backend $1 --profile release -o /tmp/w10/o/$1_$2 $d/$2.prvb > /tmp/w10/o/$1_$2.log 2>&1; r=$?; grep -A9 "^error" /tmp/w10/o/$1_$2.log | head -14; /tmp/w10/o/$1_$2; echo "$1 $2 build $r run $?"; }
for b in llvm c cranelift; do go $b $1; done
