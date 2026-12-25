# 132. Proposed: which facts a loop forgets (RFC 0132)

**The rule in this chapter is proposed by
[RFC 0132](../design/rfcs/0132-loop-writes.md). It is not accepted or
implemented.** If it is accepted, it moves to chapter 14.

r[elab.loop.writes]
The *top* of a loop is the point where each pass starts: before the
condition of a `while`, before a `for` takes its next item, and before the
body of a `loop`. A *path back* starts at the top, stays in the loop, and
ends at the top again, from the end of the body or from a `continue` of this
loop. Paths follow the written control flow, as in `ops.reachable`: no
condition is evaluated, so a write under `if false` is on one.

At the top, a fact from before the loop is known if no path back writes a
place that it reads. A write on a path that leaves the loop, by `return`,
`?` or `break`, does not count there. It does not count either when a loop
around this one comes to it again, since the loop is then entered anew.

After the top a pass knows what any code there would: what a condition, or
taking the next item, writes is forgotten in the body, in the first pass too.
So a fact from before the loop is known at an exit of the loop, and in its
`else` block, if neither a path back nor the way from the top to that exit
writes a place that it reads. The code after the loop knows it if every exit
does.

What counts as a written place, where only a part of it is written, is said
by `core.check.loop`. The rule is about places alone: a kept binding that the
loop assigns, on whichever path, is still proved on entry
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

`elab.join`, as RFC 0125 (proposed) has it: "A loop lists in the same way
each place that its body writes" reads "A loop lists in the same way each
place that a path back writes, and the end of the loop each place that a
path back or a way to one of its exits writes (`elab.loop.writes`)".
