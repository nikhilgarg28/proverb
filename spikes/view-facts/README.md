# Spike: facts that follow a view, in elaboration

Not to merge. An alternative to the Core place form of RFC 0106 (PR 475).

A call proves something about a slice it was lent. When the owner is read
again, through another `a[..]` or another call of a view function, the fact is
about an equal content and not the same one, so it is not met. Here
elaboration restates such facts for the owner and for the next view. Core's
rules and proof search are unchanged; the kernel checks each proof.

- **View functions** (`carry_view`, `moved`): along the equation in the
  function's contract, at the start and the end of the view.
- **Arrays** (`carry`, `carried`, `lend_whole`): the same two steps. When the
  loan ends, a fact about the slice is restated for the array, along
  `List.range_splice`, a new lemma proved in `ListLemmas.lean`. When `a[..]`
  is lent, a fact about the array is restated for the slice. The callee must
  state that it keeps the length.

Core's term builder also changed (`seq_list` and `seq_proof` in the kernel):
the list of a sequence written as a pair is the pair's first part, not a
projection of the pair. The content after a call is a pair whose two parts
each named the old content, so a term grew threefold with every call. The two
forms are definitionally equal. This part stands alone.

## Results

The `.accept` programs check and the `.reject` ones are refused. The `.todo`
ones should check and are still refused:

- `slice-element-to-array`: `s[0] == 7` promised of `a[..]`, then needed of
  `a`. The cause was not found.
- `slice-sorted-to-array`, `array-forall-to-slice`: a `forall` over the
  indices. An array's `a.len()` is the literal `3` in logic and a slice's is
  the length of its list, so the two propositions differ in their hypothesis
  and not only in the list. Writing `a.len()` as the length of the array's
  list would be the direct fix. It was not tried.

A general rule that moves every index's proof with its list was tried. The
kernel accepted its facts, but the search did not use them, and it carried
fewer of these programs than the rule here.

`owner-*` use a stand-in for `Vec`, since `std` has no slice view of `Vec`:
the bodies of its two view functions loop, and only their contracts matter.
`slice-element-to-array` has such a body too.

`sort(&mut a[..])` repeated on one array, then one read. Core output, and the
time of one check:

| Calls | Stack | Stack + Core fix | This branch |
|---|---|---|---|
| 1 | 48,572 B, 0.39 s | 48,566 B, 0.23 s | 717,663 B, 0.24 s |
| 3 | 479,018 B, 0.32 s | 250,373 B, 0.25 s | 11,030,546 B, 1.24 s |
| 5 | 4,356,542 B, 0.74 s | 707,414 B, 0.26 s | 27,310,120 B, 4.50 s |

Before the Core fix this branch took 183 MB and 15.1 s for five calls. What
is left is every fact about every earlier content, restated once for the
array and once for each new view.

A clean check of std on one target took 21.9 s here, one run while nothing
else ran. Earlier paired runs of the stack took 19.1 to 23.8 s.

## Tests

`proverb-core` and `proverb-elab` pass on this code, including the comparison
of the checker with the Lean model, and so does `litmus_marks` (5).

`array_slice` does NOT pass. 40 of its 41 tests do. The last,
`binary_search_on_options_and_results_agrees_with_rust`, ran out of memory at
14 GB: it searches two arrays 15 times, and lending `a[..]` restates every fact
about the array each time. A program like it (16 searches), limited to 9 GB:

| Compiler | Time | Peak memory |
|---|---|---|
| Stack | 24.9 s | 755 MB |
| Stack + Core fix | 20.4 s | 786 MB |
| The commit before the two-way rule | 20.7 s | 778 MB |
| This branch | stopped at 27 s | over 5,149 MB |

So the two-way rule for arrays is not usable as it is. The commit before it,
which restates only when a mutable loan ends, passes all 41. It takes 1.9 s
and 14.0 MB for five sorts.

## `whole-array`

Stand-ins for the conversion that RFC 0106 now proposes. Their functions take
the array itself, so each call leaves it one fresh value. They run on the
stack with PR 504 and need nothing from this branch.
