P=/home/user/mu/compiler/target/debug/proverb
f=$1; n=$(basename $f .prvb); mkdir -p w/$n; cp $f w/$n/m.prvb
o=$(PROVERB_DAEMON_IDLE=0 timeout 100 $P check w/$n/m.prvb 2>&1)
echo "== $n: $(echo "$o" | grep -E '^(error|Checked)|^ *[0-9]+ \||^ *\| .*\^' | head -${2:-3} | cut -c1-190)"
