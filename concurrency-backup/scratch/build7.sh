. /tmp/runs3/env.sh; cd /home/user/m7/compiler
timeout 7000 cargo test --workspace --no-run > /tmp/w10/build7.txt 2>&1; echo "exit $? $(date +%T)" >> /tmp/w10/build7.txt
