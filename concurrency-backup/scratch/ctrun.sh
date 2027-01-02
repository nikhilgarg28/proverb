# ctrun.sh <regex> <threads> [test filter]
. /tmp/runs3/env.sh; export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin PROVERB_DAEMON_IDLE=0; mkdir -p /tmp/w10/ct
grep -E "$1" /tmp/w10/binsct.txt | while read b; do n=$(basename $b); c=$(echo $b | sed -E 's#.*build/proverb-([a-z_0-9]+)/.*#\1#')
 (cd /home/user/ct/compiler/crates/$c; timeout 1500 /home/user/ct/compiler/$b --test-threads $2 $3 > /tmp/w10/ct/$c-$n.txt 2>&1; echo "$? $c $n $(grep -h '^test result' /tmp/w10/ct/$c-$n.txt | cut -c1-70)"); done
