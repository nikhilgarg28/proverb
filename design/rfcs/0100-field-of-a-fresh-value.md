# RFC 0100: Read a field straight off a value that no local holds

- **Status:** accepted
- **Issue:** issues/field-of-a-fresh-value.md
- **Supersedes:** none

## Summary

`f().x` and `f()?.x` read a field of a value that no local holds, as
`let t = f(); t.x` does. This adds the rules `values.place.fresh`,
`values.place.fresh.rest` and `values.place.fresh.known`, and changes the
meaning of no other. The owner chose the form on 2026-12-23
([record](../decisions/field-read-off-a-fresh-value.md)) and accepted this
RFC the same day. No compiler runs these examples yet. For most of them, the program with the `let` written out
does run today and has the outcome given here; the exceptions are under
[Unresolved questions](#unresolved-questions).

## Motivation

`?` makes calls that give a struct and are used for one field common:

```proverb-loose
let header = read_header(file)?;
let size = header.size;
```

`header` is named only to be taken apart. `values.place` says what a field
of a place is, and no rule says what a field of any other value is. The
compiler answers `read_header(file)?.size` with P0300, "not supported yet".

## Design

```proverb-loose
fn size(file: &File) -> Option<u32> { Some(read_header(file)?.size) }
```

The value of `f()?` goes into a local `t` that the program does not name, the
field is read from `t`, and `t` goes out of scope at once, before the rest of
the statement is evaluated. The rules for a local then say the rest:

- A `Copy` field is copied and any other is moved out.
- What is left in `t` is dropped. If a linear field is left, that is an error.
- If the type of `t` is itself declared `!Discard`, no field can be read this
  way: taking fields out never consumes such a value (`values.open.owned`).
- If the type of `t` implements `Drop`, `t` must be whole when it goes out of
  scope, so only a `Copy` field can be read.

A path is read in one step. `make(k).own.n` copies `n` and never moves `own`
out, so it is accepted when the type of `make(k)` implements `Drop`. Grouping
ends a path: in `(e.f).g`, the value `e.f` is moved out first.

An assignment around the read keeps its own order, install and then drop
(`mach.assign`). `p.a = make(k).own;` runs in this order:

1. `make(k)` goes into `t`, and `own` is moved out of it.
2. What is left in `t` is dropped. `p.a` still holds its old value.
3. The new value is installed in `p.a`, and then the old one is dropped.

So no destructor runs while `p.a` is without a value, as `mach.assign` wants.

The result is a value, as a call's result is. It can be an argument, an
operand or a receiver wherever a call can. It is not assigned, and a written
`&` or `&mut` does not borrow it.

What the call gives is not lost with `t`. Its proofs and permissions enter the
scope as they do for a call standing where the whole read stands:

```proverb-loose
fn make(k: u32) -> (c: Count) gives(@(c.n === k)) { .. }

fn held(k: u32) needs(@(k < 10)) {
    let x = make(k).n;
    prove!(x < 10);
}
```

A `let .. #` names what the outermost operation gives, and here that is the
field read, which gives nothing. To name an entry, write the `let`.

A field whose type mentions a sibling, such as the proof in
`struct Small { n: u32, small: @(n < 10) }`, cannot be read this way. Its type
would be about the `n` of a value that has no name.

If `e` is a place, nothing changes. That includes a place an accessor yields:
`v.at(i).n` reads that element's field and moves nothing. Constants and
logical terms are not changed either: a field of a logical term is a
projection, as before.

Indexing is not covered. `f()[i]` still needs a `let`, and so does
`f().a[i]`, since `f().a` is a value.

## Rules

| Rule | Examples |
|---|---|
| `values.place.fresh` | `litmus/values-fresh-field/read.accept.prvb`, `litmus/values-fresh-field/assigned.reject.prvb`, `litmus/values-fresh-field/lent.reject.prvb`, `litmus/values-fresh-field/lent-mut.reject.prvb` |
| `values.place.fresh.rest` | `litmus/values-fresh-field/linear-taken.accept.prvb`, `litmus/values-fresh-field/linear-rest.reject.prvb`, `litmus/values-fresh-field/linear-type.reject.prvb`, `litmus/values-fresh-field/drop-type.accept.prvb`, `litmus/values-fresh-field/drop-type.reject.prvb` |
| `values.place.fresh.known` | `litmus/values-fresh-field/fact.accept.prvb`, `litmus/values-fresh-field/fact.reject.prvb`, `litmus/values-fresh-field/permission.accept.prvb`, `litmus/values-fresh-field/permission-named.reject.prvb`, `litmus/values-fresh-field/dependent-field.reject.prvb` |

## Reworded rules

This RFC depends on when an assignment drops the old value. RFC 0082 decided
that the drop comes last (`mach.assign`), but these rules still had the order
from before it. Their text now agrees with it.

| Rule |
|---|
| `values.open.assign` |
| `core.check.assign` |
| `core.check.replace` |
| `elab.table` |
| `mach.assign` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The field has its declared type. One whose type mentions a sibling is an error. A dot that goes through `Deref` (`ops.deref.dot`) does so on `t`. |
| Contracts, logic and proofs | What the call proves and gives enters the scope as for a call in place of the read. The rule is about runtime code: a field of a logical term stays a projection. |
| Ownership and permissions | As for a local that goes out of scope. |
| Erasure and runtime behavior | The unnamed local is an ordinary one, dropped before the statement goes on. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | P0300 no longer answers these programs. Assigning or borrowing the result is P0220, and leaving something linear behind is P0311. |
| Trust model and Lean model | No Core rule changes. Elaboration produces the statements the `let` form produces. |

## Alternatives

- **Only `Copy` fields.** Nothing would be left half taken apart. But taking
  an owned field out of a call's result would need a `let`, with no gain in
  safety, since the `let` form checks the same things.
- **Keep it an error.** No rule, and one more line at each use.
- **Drop what is left at the end of the statement**, as Rust does. It allows
  a borrow of the field to last through a call. It also makes the time of a
  drop depend on the statement around the expression, and the specification
  has no such rule for any other value. If one is added later, `e.f` can
  follow it.

## Prior art

Rust reads `f()?.x` through a temporary that is dropped at the end of the
enclosing statement
([temporary scopes](https://doc.rust-lang.org/reference/destructors.html#temporary-scopes)),
and refuses to move a field out of a type that implements `Drop`
([E0509](https://doc.rust-lang.org/error_codes/E0509.html)).

## Unresolved questions

None blocks the rules. The build adds the form to the typed tree and to
elaboration, and checks each example against its `let` form on every backend.

Two examples need a compiler fix first, because the `let` form is wrong or
missing today. Moving a field out of a local whose type implements `Drop` is
accepted, against `values.open.owned`; that is being fixed on its own, and
`drop-type.reject` covers it here. A `#` on a field read is not yet reported;
`permission-named.reject` covers that.
