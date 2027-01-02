( time timeout 200 /home/user/m4/compiler/target/debug/proverb check --std /tmp/m4atom2/std ${2:-/tmp/m4try/x.prvb} ) 2>&1 | grep -A${1:-14} "^error\|real" | cut -c1-300 | head -70
