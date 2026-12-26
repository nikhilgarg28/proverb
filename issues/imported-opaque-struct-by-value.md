# An imported struct with no fields can be built and moved

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the build of `foreign.object.foreign` (RFC 0115): P0263 and P0333
- **Blocks:** `foreign.object` of RFC 0115, which rests on no expression building such a type
- **Rules:** `trust.import.struct`

## What is accepted

`trust.import.struct` says that `struct sqlite3;` in an import block is a type
that exists only behind a pointer. The compiler accepts this program, which
builds one, moves one and exchanges two:

```
import c "list.h" { struct list; trusted "x" fn list_new() -> Ptr<list>; }
fn build() -> list { list {} }
fn pass(a: list) -> list { a }
fn exchange(a: &mut list, b: &mut list) { std::mem::swap(&mut a, &mut b); }
```

C knows the size and the contents of a `list` and Proverb does not, so none of
these can do what it says. No wrong run is possible today: an import that takes
`&list` or `list` is refused (P0909), so such a value never reaches C. Once
borrows can cross (RFC 0115), C would read a `list` that Proverb made from
nothing.

The first two should be rejected as uses of an unsized type by value, and the
third as an unsized type given for a type parameter (P0263), each with an
example.

## Log

### 2026-12-23, project thread "Migrate large C++ codebases gradually"

Found while drafting RFC 0115, with `proverb check` on main at `c8698cc59`.

### 2026-12-25, project thread "Migrate large C++ codebases gradually"

Closed on the build branch of RFC 0115. The first program is P0333, the others
are P0263. Core has the same rule (`Program.foreignOk` in the model), so
elaboration cannot let one through. The examples are in
`compiler/crates/types/tests/ui/foreign-objects`.
