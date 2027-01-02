#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "$PWD/linear-run.XXXXXX")
echo "Raw samples in $out" >&2
python3 "$here/inputs.py"
bin=target/release/examples/linear_spike
run() {
 local core=$1 file=$2 runs=$3 modes=$4
 shift 4
 RUNS=$runs MODES=$modes taskset -c "$core" "$bin" "$@" > "$out/$file.csv"
}
run "${CPU_A:-3}" runtime 10 01234569 inputs/{word12,direct4,direct8,wide12,empty} &
a=$!
run "${CPU_B:-4}" logic 10 012346 inputs/{combination.accept,sum8,chain12,tightening.accept,nat-sub-split.accept,weighted,signed} &
b=$!
run "${CPU_C:-2}" stdlib 1 0123469 inputs/pow-numerals.accept
run "${CPU_C:-2}" controls 1 0123469 inputs/*.reject inputs/{invalid,ne-split.accept,multi-hop.accept,chain4}
run "${CPU_C:-2}" mutants 1 78 inputs/{word12,combination.accept,sum8}
wait "$a"
wait "$b"
run "${CPU_C:-2}" additional 10 0236 inputs/{intadd,twosided}
run "${CPU_C:-2}" primary 16 01234569 inputs/direct12
python3 "$here/report.py" "$out"
