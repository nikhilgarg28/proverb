#!/usr/bin/env bash
# Linux. Use a disposable checkout so no compiler edit reaches the caller.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
base=a64d88d959f5c76f215f47cd1d8bda3e8a04b8e8
out=$(mktemp -d "${TMPDIR:-/tmp}/proof-graphs.XXXXXXXX")
echo "Experiment files and results in $out"
git clone --quiet --local --no-checkout "$root" "$out/repo"
git -C "$out/repo" checkout --quiet --detach "$base"
git -C "$out/repo" apply "$here/experiment.patch"
cd "$out/repo/compiler"
export CARGO_TARGET_DIR="$out/target"
cargo build --locked --release -p proverb-elab --example graphs
bin=$CARGO_TARGET_DIR/release/examples/graphs
cd "$out"
python3 "$here/inputs.py" "$out/repo" inputs
mkdir export
export EXPORT="$out/export"
run() {
    local file=$1 modes=$2 count=$3
    shift 3
    MODES=$modes RUNS=$count taskset -c "${CPU:?choose a logical CPU with CPU=...}" "$bin" "$@" > "$file.csv"
}
unset FIXED
modes=0,1,3,4,7,8,32,40,63
run path "$modes" 10 inputs/{linear4,linear12,linear20,wide12,automatic}
run cuts 0,4,16,32,63 10 inputs/{weighted,tightening.accept,cuts4,cuts10,forward,combination.accept,nat-sub-split.accept}
run mix "$modes" 10 inputs/{sum,package,empty,order,reflect}
run deferred 0,4,32,63 10 inputs/lazy
run reject 0,1,3,4,7,8,16,32,40,63 0 inputs/reject*
export FIXED=1
run fixed "$modes" 20 inputs/{linear4,linear12,linear20,wide12,automatic,sum,lazy,package,empty}
run repeat "$modes" 20 inputs/{linear12,linear20,sum,lazy,package,empty}
for table in fresh fixed repeat; do
    python3 "$here/report.py" "$out" "$table" > "$table-summary.csv"
done
if [[ ${LEAN_CHECK:-0} == 1 ]]; then
    python3 "$here/unique.py" "$out" > distinct
    mapfile -t files < distinct
    python3 "$here/mutate.py" "$out"
    cd "$out/repo/lean"
    lake build Proverb.CoreSpec.Export
    lake env lean -s131072 --run "$here/Check.lean" "${files[@]}"
    for bad in "$out"/bad-*.json; do
        if lake env lean -s131072 --run "$here/Check.lean" "$bad" > "$out/negative.log"; then
            echo "corrupt input was accepted" >&2
            exit 1
        fi
        grep -F "$bad rejected" "$out/negative.log"
    done
fi
