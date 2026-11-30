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
