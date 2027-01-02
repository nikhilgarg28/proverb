export PATH=$PATH:/tmp/leantc/lean-4.36.0-linux/bin; cd /home/user/m7/lean; o=/tmp/w10/export7.txt; : > $o
timeout 7000 lake build export core-run core-erase core-instances >> $o 2>&1; echo "lake $? $(date +%T)" >> $o
timeout 7000 ./.lake/build/bin/export chapter13 ../litmus-chapter13 >> $o 2>&1; echo "export $? $(date +%T)" >> $o; echo end >> $o
