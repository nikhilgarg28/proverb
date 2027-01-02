# usage: suite2.sh <worktree> <bins> <outdir> <parallel>
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
export T=$1/compiler O=$3; mkdir -p $O; rm -f $O/*.txt
one(){ x=$1; c=$(echo $x | sed 's#target/debug/build/##; s#/.*##; s#^proverb-##'); b=$(basename $x); d=$T/crates/$c; [ -d $d ] || d=$T
 cd $d; timeout 5000 $T/$x --test-threads=1 > $O/$b.txt 2>&1; echo "$? $c $b $(grep '^test result' $O/$b.txt | cut -c1-70 | head -1)" >> $O/summary.txt; }
export -f one
L='/types-|/resolve-|proverb_elab-|build_commands'
(grep -E "$L" $2; grep -vE "$L" $2) | xargs -P$4 -I{} bash -c 'one {}'
echo ALL >> $O/summary.txt
