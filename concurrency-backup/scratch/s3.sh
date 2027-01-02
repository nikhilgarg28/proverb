. /tmp/runs3/env.sh; export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin PROVERB_DAEMON_IDLE=0
cd /home/user/cells
timeout 3000 compiler/target/debug/xtask lean-compare erase > /tmp/w10/s3/lean-erase.txt 2>&1; echo "exit $?" >> /tmp/w10/s3/lean-erase.txt
for b in $(cat /tmp/w10/bins3.txt); do n=$(basename $b); c=core; case $n in source_exec*|generics*|threads*|type_levels*|user_scopes*|trait_value*) c=testkit;; proverb_erase*|edited*|erase*) c=erase;; proverb_core*) c=core;; *) continue;; esac
 (cd compiler/crates/$c; timeout 1500 /home/user/cells/compiler/$b --test-threads 2 > /tmp/w10/s3/$n.txt 2>&1; echo "exit $?" >> /tmp/w10/s3/$n.txt); done
echo done > /tmp/w10/s3/zz.txt
