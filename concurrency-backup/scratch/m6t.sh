. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0
# args: crate-dir testfile extra..
c=$1; t=$2; shift 2; b=$(grep "^$t " /tmp/w10/m6bins.txt | grep "proverb-$c/" | head -1 | cut -d' ' -f2)
cd /home/user/m6/compiler/crates/$c; /home/user/m6/$b "$@" > /tmp/w10/m6r_${c}_$(basename $t .rs).txt 2>&1; echo "$c $t exit $?"
