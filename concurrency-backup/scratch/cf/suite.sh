. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
T=/home/user/mu/compiler; O=/tmp/w10/cf/suite; rm -rf /tmp/w10/cf/suite; mkdir -p $O
one(){ x=$1; c=$(echo $x | sed 's#target/debug/build/##; s#/.*##; s#^proverb-##'); b=$(basename $x); d=$T/crates/$c; [ -d $d ] || d=$T
 cd $d; timeout 5000 $T/$x --test-threads=1 > $O/$b.txt 2>&1; echo "$? $c $b $(grep '^test result' $O/$b.txt | cut -c1-70)" >> $O/summary.txt; }
export -f one; export T O
# long ones first
(grep -E "/types-|/resolve-|proverb_elab-|build_commands" /tmp/w10/cf/bins.txt; grep -vE "/types-|/resolve-|proverb_elab-|build_commands" /tmp/w10/cf/bins.txt) | xargs -P4 -I{} bash -c 'one {}'
echo ALL >> $O/summary.txt
