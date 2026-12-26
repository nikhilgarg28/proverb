# 146. Proposed: a statement may not ignore a value (RFC 0146)

**This chapter is from
[RFC 0146](../design/rfcs/0146-a-statement-ignores-no-value.md), accepted
2026-12-25 and not yet built.** In `ops.statement.result`
(chapter 6), it replaces the sentence that lets a `;` discard a value.

r[ops.statement.value]
In running code, unless its value is linear, the type of the expression in a statement `e;` is `()`, `!`, a
proof, or a tuple of proofs only. Any other type is an error, and the type is
read as it is written, so a type parameter is one of the others. `let _ = e;`
runs `e` and drops its value. It is accepted for a value that may be discarded
(`types.class.discard`), and the facts that `e` gives stay in scope. A linear value
may not be ignored either way.
