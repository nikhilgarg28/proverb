# Review programs of the Lean formalization (backup, 2027-01-02)

`review-programs.tar.gz` holds the test programs and scripts that Claude's reviews of the Lean model and the core checker used. It is a backup, not for merging, and nothing in it is a fix waiting to land. Some programs are wrong on purpose.

- `reviews/pr-<n>/`: programs for the review of that PR.
- `logic-functions/`: `python3 run.py s.py q.py ..` compares the compiler with the Lean model. `s.py` holds the recursion programs for RFC 0257.
- `linear/`: programs for `linear`, and the plan for milestone 7C.
- `scratch/`: programs from single review rounds.
- `repeat-check-lean.patch`: an old trial change of `lean/Reference/Check.lean` for RFC 0222, never finished.

The scripts use paths of the machine they ran on (`/tmp/..`, `/home/user/slice`), which have to be changed.
