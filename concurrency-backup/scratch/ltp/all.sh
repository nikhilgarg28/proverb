cd /home/user/mu; . /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
one() { b=$1 p=$2 d=/tmp/w10/ltp/r-$1-$2; mkdir -p $d; rm -f $d/t; cp /tmp/w10/ltp/t.prvb $d/; timeout 200 compiler/target/debug/proverb build --std /tmp/w10/lt $d/t.prvb --backend $b --profile $p -o $d/t > $d/out 2>&1; r=$?; [ $r = 0 ] || { echo "$b $p: $(grep -m2 -A6 '^error' $d/out)"; return; }; c=""; for i in $(seq 20); do timeout 20 $d/t; c="$c $?"; done; echo "$b $p:$c"; }
export -f one; printf '%s\n' "cranelift dev" "cranelift release" "c release" "llvm dev" "llvm release" | xargs -P3 -L1 bash -c 'one $0 $1'
