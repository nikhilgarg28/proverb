# 146. Proposed: a statement may not ignore a value (RFC 0146)

**This chapter is from
[RFC 0146](../design/rfcs/0146-a-statement-ignores-no-value.md). It is a
proposal, and nothing here binds yet.**

r[ops.statement.value]
In running code, the type of the expression in a statement `e;` is `()`, `!`, a
proof, or a tuple of proofs only. Any other type is an error, and the type is
read as it is written, so a type parameter is one of the others. `let _ = e;`
runs `e` and drops its value. It is accepted for a value that may be discarded
(`types.class.discard`), and the facts that `e` gives stay in scope.
