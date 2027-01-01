set -eu
dest=$PWD
src=$dest/../quote-calls
repo=/workspace/scratch/macro-std-equality-trial
rev=$(git -C "$repo" rev-parse HEAD)
root="$TMPDIR/functional/cases-${rev:0:9}"
mkdir -p "$root/results" "$root/std"
if ! test -e "$root/flow"; then ln -s "$src/../flow" "$root/flow"; fi
python3 -B "$dest/capture-migration.py" "$src/current" "$root/results/current"
python3 -B "$dest/capture-migration.py" "$src/repairs" "$root/results/repairs"
for name in original;do if ! test -e "$root/results/$name";then ln -s "$src/$name" "$root/results/$name";fi;done
cp "$src"/{migrate.py,run.py,frozen.json,known-good.json} "$root/results"
cp "$dest"/{review.py,score.py,delta.py,migrations.json,capture-migration.py,same.prvb} "$root/results"
export BASELINE_DRIVER="$TMPDIR/functional/debug/proverb" BASELINE_REVISION="$rev" BASELINE_SYSROOT="$root/std" PROVERB_SYSROOT="$root/std" PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
python3 -B "$dest/verify-library.py" "$BASELINE_DRIVER" "$repo"
cd "$root/results"
printf 'fn main() {}\n' > first.prvb
"$BASELINE_DRIVER" check --threads 1 first.prvb > first.log 2>&1
sha256sum "$BASELINE_DRIVER" "$root/std/std-64-le.core" >identity
python3 -B run.py current repairs original >run.log 2>&1
python3 -B delta.py >delta.log
python3 -B score.py >score.log
sha256sum -c identity
cat score.log
mkdir -p "$dest/${rev:0:9}"
cp identity delta.log score.log outcomes.csv "$dest/${rev:0:9}/"
tar -czf "$dest/${rev:0:9}/records.tar.gz" current.jsonl repairs.jsonl original.jsonl repairs.diff
# Capture the behavioral checks separately from the unmodified acceptance scores.
export PROVERB_CACHE_DIR="$root/poscache" PROVERB_KV_DIR="$root/poskv"
python3 -B "$dest/positive-probes.py" "$root/results/current" "$root/pos" >"$root/pos7.log"
python3 -B "$dest/check-positive-runs.py" "$root/results" "$root/pos7.log"
python3 -B "$dest/positive-core.py" "$root/pos" >"$root/positive-core.log"
sha256sum -c identity
cp "$dest"/{check-positive-runs,positive-core,positive-probes}.py "$root"/{pos7,positive-core}.log "$dest/${rev:0:9}/"
tar -czf "$dest/${rev:0:9}/positive-runs.tar.gz" -C "$root" pos
