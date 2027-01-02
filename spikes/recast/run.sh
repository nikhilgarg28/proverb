#!/bin/sh
# Checks each program and compares with the verdict in its name. A `.run` program must also exit with 42.
# usage: run.sh <proverb> [<program>..]
bin=$1; shift
export PROVERB_DAEMON_IDLE=0
here=$(cd "$(dirname "$0")" && pwd)
[ $# -gt 0 ] || set -- "$here"/programs/*.prvb
bad=0
for f in "$@"; do
    n=$(basename "$f" .prvb); t=$(mktemp -d); cp "$f" "$t/p.prvb"
    out=$(cd "$t" && "$bin" check p.prvb --offline 2>&1); rc=$?
    code=$(printf '%s\n' "$out" | sed -n 's/^error\[\(P[0-9]*\)\].*/\1/p' | head -1)
    got=accept; [ $rc -eq 0 ] || got=reject
    case $n in *.run) want=accept;; *) want=${n##*.};; esac
    exit_code=
    case $n in *.run) (cd "$t" && "$bin" run p.prvb --offline >/dev/null 2>&1); exit_code=$?; [ $exit_code -eq 42 ] || got=wrong;; esac
    [ "$got" = "$want" ] && v=ok || { v=DIFFERS; bad=1; }
    echo "$v $n ${code:-} ${exit_code:+exit $exit_code}"
    rm -rf "$t"
done
exit $bad
