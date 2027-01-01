set -eu
cd /workspace/macro-port/flow
td=$1
export BASELINE_DRIVER="$td/trial-jit" BASELINE_REVISION="$(cat "$td/trial-revision")" BASELINE_SYSROOT="$td/root" TMPDIR="$td"
test "$BASELINE_REVISION" = "$(git -C /workspace/scratch/macro-std-equality-trial rev-parse 39f8bacea)"
python3 -B run.py current repairs original >run.log 2>&1
python3 -B compare.py >delta.log
python3 -B score.py >score.log
cat score.log
