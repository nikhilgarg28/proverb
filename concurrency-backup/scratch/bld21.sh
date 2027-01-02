. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
# mode(fix|old) profile prog backends..
mode=$1; prof=$2; prog=$3; shift 3
[ $mode = old ] && export TRIAL_SPARE=1
d=/tmp/w10/s21_${mode}_$prog; mkdir -p $d /tmp/w10/bin21$mode; cp -n /tmp/w10/bin21/proverb /tmp/w10/bin21$mode/; cp /tmp/w10/cell/$prog.prvb $d/; [ -d $d/std ] || cp -r /home/user/sk/std $d/std
for b in "$@"; do o=/tmp/w10/o/21_${mode}_${prof}_${b}_$prog
PROVERB_CACHE_DIR=/tmp/w10/c21_$mode timeout 280 /tmp/w10/bin21$mode/proverb build --std $d/std --backend $b --profile $prof -o $o $d/$prog.prvb > $o.log 2>&1; r=$?; grep -A9 "^error" $o.log | head -12; $o; echo "$mode $prof $b $prog build $r run $?"; done
