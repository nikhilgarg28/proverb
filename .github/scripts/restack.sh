#!/usr/bin/env bash
# Move stacked branches from merged branches to another base.
#
#   restack.sh <new> <old>... -- <branch>...
#
# Each named branch that contains one of the commits <old> is rebased so
# that the commits it has on top of the nearest <old> are on top of <new>. A
# branch stacked on another of the named branches stays stacked on it: it is
# moved onto the moved branch, not onto <new>.
#
# After pull requests are merged into main, <old> are the heads their
# branches had and <new> is main: the pull requests stacked on them then hold
# only their own commits on top of main, however the merges were made (merge
# commit, squash or rebase) and in whatever order.
#
# The branches are local branches. For each one moved, a line
# `<branch> <old head> <new head>` is printed. On a conflict the rebase is
# aborted, the branch is left as it was, a line `conflict <branch>` is
# printed. Those stacked on it have the same commit, and conflict too.
set -euo pipefail

new=$(git rev-parse --verify "$1^{commit}")
shift
# `<commit> <base>`: what is on top of <commit> goes on top of <base>
moves=()
while [ "$1" != -- ]; do
  moves+=("$(git rev-parse --verify "$1^{commit}") $new")
  shift
done
shift
merged=" ${moves[*]%% *} "

# fewest commits on top of <new> first, so that a branch is moved before the
# branches stacked on it
branches=$(
  for b in "$@"; do
    head=$(git rev-parse --verify "refs/heads/$b")
    [[ "$merged" = *" $head "* ]] && continue
    echo "$(git rev-list --count "$new..$head") $b $head"
  done | sort -n
)

while read -r _ b head; do
  [ -n "${b:-}" ] || continue
  # the nearest commit below this branch whose move is known
  from='' onto='' nearest=-1
  for move in "${moves[@]}"; do
    commit=${move% *}
    if git merge-base --is-ancestor "$commit" "$head"; then
      c=$(git rev-list --count "$commit..$head")
      if [ "$nearest" -lt 0 ] || [ "$c" -lt "$nearest" ]; then
        nearest=$c from=$commit onto=${move#* }
      fi
    fi
  done
  [ -n "$from" ] || continue
  if git rebase --quiet --onto "$onto" "$from" "$b" >/dev/null 2>&1; then
    moves+=("$head $(git rev-parse HEAD)")
    echo "$b $head $(git rev-parse HEAD)"
  else
    git rebase --abort >/dev/null 2>&1 || true
    echo "conflict $b"
  fi
done <<< "$branches"
