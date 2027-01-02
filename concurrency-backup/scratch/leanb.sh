export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin; cd /home/user/mx7/lean
lake build reference core-erase core-instances core-run export test-core-spec-kernel 2>&1 | grep -v "^✔\|^ℹ" | tail -40; echo done
