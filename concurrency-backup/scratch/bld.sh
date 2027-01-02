. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; B=${BIN:-bin14}
go(){ d=/tmp/w10/s_$1_$2; mkdir -p $d; cp /tmp/w10/blk2/$2.prvb $d/; rsync -a --delete /home/user/sk/std/ $d/std/ 2>/dev/null || { rm -r $d/std; cp -r /home/user/sk/std $d/std; }; PROVERB_CACHE_DIR=/tmp/w10/c_$1 timeout 280 /tmp/w10/$B/proverb build --std $d/std --backend $1 --profile release -o /tmp/w10/o/$1_$2 $d/$2.prvb > /tmp/w10/o/$1_$2.log 2>&1; echo "$1 $2 build $?"; grep -A9 "^error" /tmp/w10/o/$1_$2.log | head -${L:-14}; }
for p in $P; do for b in ${BK:-llvm c cranelift}; do go $b $p & done; wait; done
