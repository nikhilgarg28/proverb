#!/usr/bin/env bash
# Supply the installed driver and matching sysroot. Use a new workspace and
# cache for each sequence, retaining them for diagnostic inspection.
set -eu
: "${BASELINE_DRIVER:?set an absolute path to proverb}"
: "${PROVERB_SYSROOT:?use the matching installed sysroot}"
here=$(cd "$(dirname "$0")" && pwd)
cases="$here/441107048/probes"
root=$(mktemp -d "${TMPDIR:-/tmp}/subject-edits.XXXXXXXX")
echo "$root"
export PROVERB_DAEMON_IDLE=0 PROVERB_CACHE_DIR="$root/cache" PROVERB_KV_DIR="$root/kv"
run_case() {
    local input=$1 expected=$2 at=$3 status=0
    shift 3
    cp "$cases/$group/$input" "$source_file"
    "$BASELINE_DRIVER" run "$@" --threads 1 >"$input.log" 2>&1 || status=$?
    printf '%s %s %s\n' "$group" "$input" "$status"
    if [[ $status != "$expected" ]]; then cat "$input.log";exit 1;fi
    if [[ -n $at ]];then
        [[ $(grep -c '^error' "$input.log") == 1 ]]
        grep -Fx 'error[P0271]: subject `P` requires `Named`' "$input.log"
        grep -F "$source_file:$at" "$input.log"
    fi
}
group=edits
mkdir "$root/$group"
cd "$root/$group"
source_file=main.prvb
run_case original 43 '' "$source_file"
run_case changed 47 '' "$source_file"
run_case missing 1 4:10 "$source_file"
run_case later 49 '' "$source_file"
run_case original 43 '' "$source_file"
group=imported
mkdir "$root/$group"
cd "$root/$group"
cp -R "$cases/$group/app" "$cases/$group/tools" .
source_file=app/src/main.prvb
run_case original 43 '' app
run_case changed 45 '' app
run_case missing 1 2:10 app
run_case original 43 '' app
