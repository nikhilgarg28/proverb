#!/usr/bin/env bash
# Move stacked branches from one base to another.
#
#   restack.sh <old> <new> <branch>...
#
# Each named branch that contains the commit <old> is rebased so that the
# commits it has on top of <old> are on top of <new>. A branch stacked on
# another of the named branches stays stacked on it: it is moved onto the
# moved branch, not onto <new>.
#
# After a pull request is merged into main, <old> is the head its branch had
# and <new> is main: the pull requests stacked on it then hold only their
# own commits on top of main, however the merge was made (merge commit,
# squash or rebase).
#
# The branches are local branches. For each one moved, a line
# `<branch> <old head> <new head>` is printed. On a conflict the rebase is
# aborted, the branch is left as it was, a line `conflict <branch>` is
# printed, and the branches stacked on it are left too.
set -euo pipefail

old=$(git rev-parse --verify "$1^{commit}")
new=$(git rev-parse --verify "$2^{commit}")
shift 2

# the branches to move, fewest commits on top of <old> first, so that a
# branch is moved before the branches stacked on it
candidates=$(
  for b in "$@"; do
    head=$(git rev-parse --verify "refs/heads/$b")
    [ "$head" = "$old" ] && continue
    git merge-base --is-ancestor "$old" "$head" || continue
    echo "$(git rev-list --count "$old..$head") $b $head"
  done | sort -n
)

declare -A moved=()     # old head -> new head
declare -A failed=()    # old head -> 1
while read -r _ b head; do
  [ -n "${b:-}" ] || continue
  # the nearest branch below this one that has been dealt with
  from=$old onto=$new nearest=-1 blocked=0
  for h in "${!moved[@]}" "${!failed[@]}"; do
    if git merge-base --is-ancestor "$h" "$head"; then
      c=$(git rev-list --count "$h..$head")
      if [ "$nearest" -lt 0 ] || [ "$c" -lt "$nearest" ]; then
        nearest=$c from=$h
        if [ -n "${failed[$h]:-}" ]; then blocked=1; else blocked=0 onto=${moved[$h]}; fi
      fi
    fi
  done
  if [ "$blocked" = 1 ]; then
    failed[$head]=1
    echo "conflict $b"
    continue
  fi
  if git rebase --quiet --onto "$onto" "$from" "$b" >/dev/null 2>&1; then
    moved[$head]=$(git rev-parse HEAD)
    echo "$b $head ${moved[$head]}"
  else
    git rebase --abort >/dev/null 2>&1 || true
    failed[$head]=1
    echo "conflict $b"
  fi
done <<< "$candidates"
