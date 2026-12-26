# 132. Proposed: which facts a loop forgets (RFC 0132)

**The rule in this chapter was accepted on 2026-12-25 with
[RFC 0132](../design/rfcs/0132-loop-writes.md), and it is implemented.** Its
text stays here until the rules of accepted RFCs move to their chapters.
Where chapters 14 and 40 say less, this chapter holds.

r[elab.loop.writes]
The *top* of a loop is the point where each pass starts: before the
condition of a `while`, before a `for` takes its next item, and before the
body of a `loop`. A *path back* starts at the top, stays in the loop, and
ends at the top again, from the end of the body or from a `continue` of this
loop. Paths follow the written control flow, as in `ops.reachable`: no
condition is evaluated, so a write under `if false` is on one.

A *fact from before the loop* is one that is known when the loop is first
entered, for a `for` after its head is evaluated. At the top it is known if
no path back writes a place that it reads. A write that no path back passes
does not count there, as one followed by a `return`, by a `?` that leaves the
loop, or by a `break` of this loop. It does not count either when a loop
around this one comes to it again, since the loop is then entered anew.

After the top a pass knows what any code there would: what a condition, or
taking the next item, writes is forgotten in the body, in the first pass too.
At the condition-false exit, and at the start of the `else` block, a fact
from before the loop is known if neither a path back nor the way from the top
to there writes a place that it reads. The code after the loop knows it if no
path back writes such a place, and neither does a way from the top to the end
of the loop: to a `break`, or through the false condition and the whole
`else` block.

A path writes a place that it assigns or moves out, that it lends by `&mut`,
to a call, a closure or an alias, whether or not anything is written through
the loan, and that the end of a scope on it writes, by a `drop` or the exit of
a `using`. The scopes that a `continue`, `break` or `return` leaves are on its
path. Where only a part of a place is written, `elab.join` and
`logic.version` say what counts. The rule is about places alone: a kept
binding that the loop assigns, on whichever path, is still proved on entry
(`logic.kept.loop`).

```
while i < 10 {
    let mut j = 0;
    while j < 5 {
        if v[i] == j { i = i + 1; return i; }   // i < 10 is known in v[i]
        j = j + 1;
    }
    i = i + 1;
}
```

## Revised rules

`ops.loop.gives`, revised: what the condition-false exit knows of facts from
before the loop, for `while` and for `for`, is what `elab.loop.writes` says.
This replaces "the facts about places the loop does not write
(`core.check.loop`); facts from before the loop about a place the loop writes
are not known there", and "the facts about places the loop does not write"
for a `for`.

`elab.join`, revised: "At a merge after an `if` or `match`, each place written
in some branch is listed in the join point" reads "At a merge after an `if`
or `match`, each place that a path to the merge writes is listed in the join
point. A write on a path that leaves before the merge, by `return`, `?`,
`break` or `continue` or in a call that does not return, does not count".
Without this a loop would not list a place to which a merge inside it gave a
new value.

RFC 0125, accepted and not merged, adds to `elab.join`: "A loop lists in the
same way each place that its body writes". This reads "A loop lists in the
same way each place that a path back writes, and the end of the loop each
place that a path back or a way to one of its exits writes
(`elab.loop.writes`)".

`logic.facts.loop-exit`, as chapter 40 revises it: "After a loop, what is known
is what its kept bindings carry and what its `gives` states" gains ", and
the facts from before the loop that `elab.loop.writes` keeps".
