mark.py (`write <files>`) adds `?Send` to std's and foundation's type parameters, associated types and trait `Self`s.
tmpl.py did the same for the templates of xtask's stdgen; run it once only.
Corrected by hand afterwards, so redo this on newly marked files:
- `State` as a logical index parameter (`e: State`, `s: State` in std/lifetime) is not the trait `State`: no mark.
- The result type of a closure that is passed on (`R` in min_by, max_by, is_sorted_by, *_by_key, try_for_each, try_fold, try_rfold; `type Output` of Invoke*Output): no mark, see issues/closure-calls-not-inferred.md item 4.
- `Model::M`: no mark, a model has `Send` whatever its type is.
- `Typed` and `Charter` are also declared in lean/Proverb/CoreSpec/Shares.lean, which must carry the same mark (then export the stored programs).
- static_mut*.prvb stay unmarked.
At the join with main, only files that main changed need the script.
