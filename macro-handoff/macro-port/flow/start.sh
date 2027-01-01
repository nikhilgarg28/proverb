set -eu
cd /workspace/macro-port
while ! grep -q 'Finished .*release' scaling/release.log; do
    if grep -q '^error' scaling/release.log; then tail -8 scaling/release.log;exit 1;fi
    sleep 10
done
d="$TMPDIR/release-39f8bacea"
export PROBE_LABEL="$d" PROVERB_DAEMON_IDLE=0 PROVERB_SYSROOT="$d/root"
mkdir -p "$d/root"
test "$(git -C /workspace/scratch/macro-std-equality-trial rev-parse HEAD)" = 39f8bacea8a0c7ff2aed643c213f200ec112f1d6
cp "$1/release/proverb" "$d/trial-jit"
git -C /workspace/scratch/macro-std-equality-trial rev-parse HEAD >"$d/trial-revision"
python3 -B trait-loop/sparse_probe.py check --spares 64 >flow/first.jsonl
sha256sum "$d/trial-jit" "$d/root/std-64-le.core" > flow/identity
bash flow/replay.sh "$d"
sha256sum -c flow/identity
export TRIAL_REV="$(cat "$d/trial-revision")"
python3 -B flow/edits.py >flow/edits.log
sha256sum -c flow/identity
python3 -B flow/full_compare.py >flow/verified.log
python3 -B scaling/subject.py >flow/subject.log
