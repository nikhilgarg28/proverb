#!/bin/bash
. /tmp/runs3/env.sh; [ -z "$1" ] && exit 0
b=$1; n=$(basename $b); k=$(echo $b | sed -E 's#.*/build/([^/]+)/.*#\1#'); c=${k#proverb-}; c=${c//-/_}
d=/home/user/mx7/compiler/crates/$c
for x in /home/user/mx7/compiler/$k /home/user/mx7/$k /home/user/mx7/jitter /home/user/mx7/jitter/${k#jitter-}; do [ -d $d ] || d=$x; done
cd $d || exit 0
o=/tmp/w10/t/$c-${n%-*}.txt; grep -q "^exit 0" $o 2>/dev/null && exit 0
s=$(date +%s)
PROVERB_DAEMON_IDLE=0 RUST_TEST_THREADS=2 timeout 2800 /home/user/mx7/compiler/$b > $o 2>&1
echo "exit $? $(( $(date +%s)-s ))s" >> $o
exit 0
