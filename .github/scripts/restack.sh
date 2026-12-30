#!/usr/bin/env bash
# Move stacked branches from merged branches to another base.
#
#   restack.sh <new> <old>... -- <branch>...
#
# Each named branch that contains one of the commits <old> is rebuilt so
# that the commits it has on top of the nearest <old> are on top of <new>. A
# branch stacked on another of the named branches stays stacked on it: it is
# moved onto the moved branch, not onto <new>. Commits that a branch got by
# joining <new> are not replayed, and neither are its merge commits.
#
# After pull requests are merged into main, <old> are the heads their
# branches had and <new> is main: the pull requests stacked on them then hold
# only their own commits on top of main, however the merges were made (merge
# commit, squash or rebase) and in whatever order.
#
# The branches are local branches. For each one moved, a line
# `<branch> <old head> <new head>` is printed. Where a commit conflicts, or a
# merge commit has a change of its own that would be lost, the branch is left
# as it was, and a line `stays <branch> <why>` is printed. The branches
# stacked on it have the same commit, and stay too.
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
  own=("$head" "^$from" "^$onto")
  # what a merge commit has that joining its parents again does not give
  if [ -n "$(git log --merges --remerge-diff --format= "${own[@]}")" ]; then
    echo "stays $b a merge commit of it has a change of its own, which would be lost"
    continue
  fi
  git checkout --quiet --detach "$onto"
  commits=$(git rev-list --reverse --topo-order --no-merges "${own[@]}")
  if [ -z "$commits" ] ||
    git cherry-pick --allow-empty --empty=drop $commits >/dev/null 2>&1; then
    git branch --quiet --force "$b" HEAD
    moves+=("$head $(git rev-parse HEAD)")
    echo "$b $head $(git rev-parse HEAD)"
  else
    git cherry-pick --abort
    echo "stays $b a commit of it conflicts"
  fi
done <<< "$branches"
