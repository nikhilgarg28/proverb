# Point at the first failing step inside a proof

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Blocks:** repairing quantified scanner and decoder invariants
- **Rules:** `logic.prove`, `logic.hole`

## Reproducer

In [the scanner proof](https://github.com/nikhilgarg28/proverb/blob/b21f5a35f/crucible/bplus/src/impl.prvb)
forward the result of `prior(j, p, q)` directly in `push` instead of
binding it and searching. P0200 pointed at the enclosing closure.
In the LZ4 decoder, masking the match nibble with 7 instead of 15
produced P0312 at the whole function.

## Done when

For both programs keep the innermost available failing span and show
the expected proposition and actual evidence in source terms. Assert the
text and JSON coordinates, including after a preceding line is inserted.
Keep the enclosing obligation as context. Do not change the verdict.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #973

Keep the node of the written hole by its proof ID, and the direct
application in a proof closure together with the declared propositions
of its input and output. The B+ tree error moved from `prev` to
`prior(j, p, q)` at 259:13. The decoder error moved from `decode` to
the hole at 433:39 and shows the immutable binding `token & 7` alongside
the required `low === (t & 15)`.

The driver test `proof_inputs_keep_their_site_and_annotation_after_an_edit`
checks both renderings after a line shift, both repairs, and a mutable
local whose initial value must not be reported as its current one.
The checker makes no extra proof attempt. A closure with multiple
possible failing statements keeps the enclosing site.

### 2026-12-29, PR #973

The [allocator range trial](https://github.com/nikhilgarg28/proverb/blob/a0ad8ede5/examples/ranges/README.md)
exposed a second way to lose the site. Passing the first proof to both
arguments of an explicitly instantiated `compose` made the following
`let inside: @(0 < 1) = _;` fail. The kernel had already rejected the
previous binding. It now records the first bad entry as it checks the
context, without retrying each prefix. When the call has a unique
source site, the diagnostic points there. On ambiguous input the
declaration is safer than blaming an unrelated hole.

`a_wrong_proof_argument_is_not_blamed_on_a_later_hole` compares text
and JSON at the same call with and without the later hole, after a line
edit, after a different error in the hole and after both repairs.
`a_bad_context_reports_its_entry_even_after_a_shared_prefix` checks
repeated names and recovery across two invalid entries.

### 2026-12-29, PR #973, cost of a later hole

[A long chain of aliases](https://github.com/nikhilgarg28/proverb/blob/fc48664ea/examples/allocators/DIARY.md#how-much-does-reporting-the-right-call-cost)
exposed wasted work even after the error moved to the right call.
At 512 aliases, both main and `a3231ae9c` spent over five seconds
rejecting a bad argument followed by a hole. Removing only the hole
brought the rejection below 250 ms. A temporary timer showed that
both search and the explanation of its failure ran under the invalid
binding.

When the walk reaches a hole under new definitions, check for a
rejected binding before collecting candidate proofs or explaining a
failed search. The kernel already retains the checked prefix. Use the
same error path that locates the rejected argument.
`a_bad_definition_stops_the_walk_before_a_later_hole` checks that an
ill-typed definition stops filling even when its stated type matches
the goal exactly. A valid definition works both before and after it.
