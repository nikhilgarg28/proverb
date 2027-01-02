# lane.sh <worktree> <list> <outdir> <regex> <threads>
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
T=$1/compiler; mkdir -p $3
grep -E "$4" $2 | while read x; do
  c=$(echo $x | sed 's#target/debug/build/##; s#/.*##; s#^proverb-##; s#-#_#g'); b=$(basename $x); d=$T/crates/$c; [ -d $d ] || d=$T/$c; [ -d $d ] || d=$T
  (cd $d; timeout 3000 $T/$x --test-threads=$5 > $3/$c-$b.txt 2>&1; echo "$? $c $b $(grep '^test result' $3/$c-$b.txt | cut -c1-70)" >> $3/summary.txt)
done
