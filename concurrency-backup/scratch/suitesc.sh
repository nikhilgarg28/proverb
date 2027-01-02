# suitep.sh <crate-regex> <threads>: runs the built test programs of cp
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
T=/home/user/sc/compiler; mkdir -p /tmp/w10/suitesc
grep Executable /tmp/w10/sc-tests.txt | sed 's/.*(\(.*\))/\1/' | grep -E "$1" | while read x; do
  c=$(echo $x | sed 's#target/debug/build/##; s#/.*##; s#^proverb-##; s#-#_#g'); b=$(basename $x); d=$T/crates/$c; [ -d $d ] || d=$T/$c; [ -d $d ] || d=$T
  (cd $d; timeout 1500 $T/$x --test-threads=$2 > /tmp/w10/suitesc/$c-$b.txt 2>&1; echo "$? $c $b $(grep '^test result' /tmp/w10/suitesc/$c-$b.txt | cut -c1-70)")
done
