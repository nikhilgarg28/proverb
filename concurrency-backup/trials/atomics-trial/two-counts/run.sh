( time timeout 280 /home/user/m4/compiler/target/debug/proverb check --std /tmp/arc2/std /tmp/m4try/x.prvb ) 2>&1 | grep -A${1:-14} "^error\|^real" | cut -c1-260 | head -${2:-70}
