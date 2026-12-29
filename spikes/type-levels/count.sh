#!/bin/bash
# Count the instructions the trial kernel runs to check std, and nothing before that.
#   count.sh <the built example `levels`> <folder of nodes.py> plain|lifted
set -e
out=$(mktemp -d)
RULE=1 COUNT=$3 valgrind --tool=callgrind --instr-atstart=no --callgrind-out-file="$out/callgrind" \
    "$1" "$2" > "$out/log" 2> "$out/err" &
run=$!
until grep -q READY "$out/err"; do
    kill -0 $run || { cat "$out/err"; exit 1; }
    sleep 1
done
callgrind_control -i on $run > /dev/null
wait $run
grep Collected "$out/err"
echo "by function: callgrind_annotate $out/callgrind"
