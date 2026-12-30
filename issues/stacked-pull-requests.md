# Stacked pull requests are moved onto main after each merge

- **Kind:** decision
- **Status:** open

## Question

Work that builds on an unmerged pull request is opened as a branch on top
of it. When a pull request is merged with "Rebase and merge" or "Squash
and merge", its commits reach `main` as new commits, and the branches
stacked on it then conflict with `main`. Is the remedy below the one
wanted?

## What was done

`.github/workflows/restack.yml` runs on every push to `main`. If the push
merged a pull request, it rebases each open pull request that contains the
merged branch's head so that it holds only its own commits on top of
`main`, keeping stacked branches stacked, force-pushes them, and starts CI
on each, since a push by a workflow starts no workflow. On a conflict it
leaves the branch alone and comments on the pull request. The logic is
`.github/scripts/restack.sh`, which was tried on the real branches after
#5 was merged, and on copies of them merged each of the three ways.

## Options

- **A.** Keep it. Any merge method works; history stays linear; the bot
  rewrites pull request branches.
- **B.** Allow only "Create a merge commit" in the repository settings and
  delete the workflow. Nothing is rewritten; `main` gets merge commits.

## Log

### 2026-11-30, PR #6

#5 was merged by rebase and #6 then conflicted with `main`. #6, #7 and #8
were moved onto `main` by the script, and the workflow was added to #6 so
that it is on `main` from the next merge on.

### 2026-12-30

Several pull requests were merged within minutes. Each merge cancelled the
run that waited for the one before it, so the branches stacked on #1060 were
never moved. A run now takes all pull requests merged since the last run that
succeeded, and moves each branch from the nearest merged one below it.

It also no longer replays commits that a branch got by joining main, which
could bring back what main had reverted. A branch with a change made in a
merge commit is left alone and gets a comment, as a replay would lose the
change. All branches are pushed together or not at all.
