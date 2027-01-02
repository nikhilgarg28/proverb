. /tmp/runs3/env.sh; export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin PROVERB_DAEMON_IDLE=0; cd /home/user/m9/lean
lake build reference core-erase core-instances 2>&1 | grep -E "error|success" | head -20
cd ..; for s in "resolve" "instances" "erase" "types --only static" "types --only global"; do echo "== $s $(date -u +%T)"; compiler/target/debug/xtask lean-compare $s 2>&1 | tail -25; done; echo all done
