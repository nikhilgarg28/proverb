# Cleanup on early exit

- **Kind:** decision
- **Status:** open

## Question

Cleanup on early exit: `?` is refused while a linear value is live, so fallible code over linear containers nests `match`. `using` does not answer it, because its exit takes no arguments; `defer` would

## Where

[design/c-and-zig-audit.md](../design/c-and-zig-audit.md), [design/scopes.md](../design/scopes.md)

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, RFC 0002 proposal

[RFC 0002](../design/rfcs/0002-try-blocks.md) proposes local try destinations
and exit-sensitive linear checking. Keeping a resource outside the block
can permit explicit cleanup in its continuation. Resources created inside
the block and arbitrary cleanup needing runtime arguments still need an
answer; this issue remains open and its earlier question is unchanged.
