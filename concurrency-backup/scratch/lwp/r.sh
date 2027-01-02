# r.sh LIMIT TIMES backend profile
cd /tmp/w10/lwp; mkdir -p d$1-$2-$3-$4; F=d$1-$2-$3-$4/q.prvb; sed "s/LIMIT/$1/; s/TIMES/$2/; s/TOTAL/$(($2*2))/" q.prvb > $F
. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; timeout 100 /home/user/mu/compiler/target/debug/proverb build $F --backend $3 --profile $4 -o d$1-$2-$3-$4/q.out 2>&1 | grep -E "^error" -A9 | head -40
s=$(date +%s.%N); timeout ${5:-20} d$1-$2-$3-$4/q.out; e=$?; echo "$1 $2 $3 $4: exit $e, $(echo "$(date +%s.%N) - $s" | bc) s"
