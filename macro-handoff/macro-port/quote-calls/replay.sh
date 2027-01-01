set -eu
rev=$(git -C /workspace/scratch/macro-std-equality-trial rev-parse HEAD)
test "$1" = "$rev"
target=/dev/shm/proverb-macro-release.R23p17S1
grep -q 'Finished .*release' release-build.log
d="$TMPDIR/release-${rev:0:9}"
mkdir -p "$d/root"
export PROBE_LABEL="$d" PROVERB_DAEMON_IDLE=0 PROVERB_SYSROOT="$d/root"
cp "$target/release/proverb" "$d/trial-jit"
echo "$rev" > "$d/trial-revision"
python3 -B ../trait-loop/sparse_probe.py check --spares 64 >first.jsonl
sha256sum "$d/trial-jit" "$d/root/std-64-le.core" >identity
export BASELINE_DRIVER="$d/trial-jit" BASELINE_REVISION="$rev" BASELINE_SYSROOT="$d/root" TMPDIR="$d"
python3 -B run.py current repairs original >run.log 2>&1
python3 -B verify.py >verified.log
python3 -B score.py >score.log
sha256sum -c identity
