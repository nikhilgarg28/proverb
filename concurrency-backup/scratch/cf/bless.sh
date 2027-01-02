. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0 BLESS=1
T=/home/user/mu/compiler; O=/tmp/w10/bless; mkdir -p $O
r(){ c=$1; b=$(grep "/$2-" /tmp/w10/cf/bins.txt | head -1); shift 2; (cd $T/crates/$c; $T/$b "$@" > $O/$c-$(basename $b).txt 2>&1; echo "$? $c $b" >> $O/sum.txt); }
(r testkit litmus_marks --test-threads=1; true) &

(r types types litmus_programs_check --test-threads=1) &
(r resolve litmus --test-threads=1) &
wait; echo done
