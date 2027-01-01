set -euo pipefail
dir=$1
export PROBE_LABEL="$TMPDIR/release-$(cut -c1-9 "$dir/revision")" PROVERB_DAEMON_IDLE=0
sha256sum -c "$dir/identity"
for mode in live verify restart;do
    args=("$mode")
    if [[ "$mode" = verify ]];then args=(live --verify);fi
    for kind in methods proof;do
        arg=()
        if [[ $kind = proof ]];then arg=(--fields);fi
        taskset -c 4 python3 -B stage.py "${args[@]}" "${arg[@]}" --spares 64 |gzip -1 >"$dir/$kind-$mode.jsonl.gz"
    done
done
taskset -c 4 python3 -B stage.py live --spares 3000 |gzip -1 >"$dir/methods-large.jsonl.gz"
sha256sum -c "$dir/identity"
