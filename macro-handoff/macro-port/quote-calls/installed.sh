set -eu
mkdir -p "$TMPDIR/calls-runs"
if ! test -e runs; then ln -s "$TMPDIR/calls-runs" runs;fi
bash replay.sh "$(cat revision)" >replay.log 2>&1
bash controls.sh . >controls.log 2>&1
python3 -B check-controls.py . >checked.log
export DRIVER="$TMPDIR/release-$(cut -c1-9 revision)/trial-jit"
python3 -B cases.py >installed.log
diff -u <(sort lean.log|cut -d' ' -f1,2) <(cut -d' ' -f1,2 installed.log)
echo "Installed comparison matched"
