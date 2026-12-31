# RFC 0217 is accepted: values in a cell may change behind `&`

- **Aliases:** —
- **Date (UTC):** 2026-12-31 07:54Z
- **Rules or area:** `cell.primitive`, `cell.id`, `cell.right`, `cell.right.shared`, `cell.right.step`, `cell.right.frozen`, `cell.holds`, `cell.bytes`, `std.cell.atomic`, `std.cell.local`, `std.cell.lock`, `types.borrow.still`
- **Source:** the owner, choosing "Accept it" on the card "Accept RFC 0217, which lets values change behind `&` inside a cell?" in the thread that builds concurrency
- **Serves:** —
- **Recorded in:** RFC 0217
- **Audit:** changes the decision that `&x` never changes in RFC 0134, for what lies in a cell
