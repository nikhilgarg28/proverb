# Which variants still require explicit use after a failed pattern?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0238
- **Rules:** `ops.pat.linear`

Does [RFC 0238](../design/rfcs/0238-failed-patterns.md) capture the
[Nikhil's decision](https://github.com/nikhilgarg28/proverb/pull/1241#issuecomment-8273325078)?
The recommendation is to check the remaining outer variants and defer
reasoning about failures inside nested patterns.

## Log

- 2026-12-31: Nikhil settled the principle. The proposed wording awaits review.
