# Which writes make a loop forget a fact?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0132 ([loop-forgets-only-what-comes-back](../design/decisions/loop-forgets-only-what-comes-back.md))
- **Blocks:** the build of RFC 0132
- **Rules:** `elab.loop.writes`, `elab.join`

## Question

A loop forgets each fact about a place that its body writes, wherever the
write is. So `i = i + 1; return i;` in an inner loop loses `i < n` for that
whole loop, although no pass starts after the write.

| Option | Effect |
|---|---|
| (a) Count only the writes on a path back to the top (recommended) | The fact stays. Only the elaborator changes, and the core checks what it says |
| (b) Leave it as it is | Such a write has to be written another way, here `return i + 1;` |

## Log

### 2026-12-25, project thread "Add labels for outer loops"
Found while designing labels, where `i = i + 1; continue 'rows;` meets it, and
first proposed as a part of RFC 0097. The owner put the build of that RFC
off. Told that this part helps without labels, the owner said "That feels
like a useful thing", so it has an RFC of its own.

A fresh review of the draft showed that merges after an `if` or `match` need
the same rule, and that the text kept facts which an `else` block or the head
of a `for` had written over. Both are changed, and its other points answered.
