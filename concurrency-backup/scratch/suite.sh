# suite.sh <crate-regex> <threads> : runs each built test program from its crate's folder
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
T=/home/user/cells/compiler; mkdir -p /tmp/w10/suite
grep Executable /tmp/w10/build-all.txt | sed 's/.*(\(.*\))/\1/' | grep -E "$1" | while read x; do
  c=$(echo $x | sed 's#target/debug/build/##; s#/.*##; s#^proverb-##; s#-#_#g'); b=$(basename $x); d=$T/crates/$c; [ -d $d ] || d=$T/$c; [ -d $d ] || d=$T
  (cd $d; timeout 1500 $T/$x --test-threads=$2 > /tmp/w10/suite/$c-$b.txt 2>&1; echo "$? $c $b $(grep '^test result' /tmp/w10/suite/$c-$b.txt | cut -c1-70)")
done
