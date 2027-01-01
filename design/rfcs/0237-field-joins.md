# RFC 0237: Drop a remaining whole field before a merge

- **Status:** proposed
- **Issue:** issues/field-joins.md
- **Supersedes:** none

## Summary

Extend the path-end drop for a whole owned local to a whole field of an
owned product. The other fields keep their ordinary availability.

## Motivation

Suppose take consumes a guard and use_guard reads its argument.

```proverb
struct S { a: G, b: G }
fn f(s: S, c: bool) {
    if c { take(s.a); } else {}
    use_guard(&s.b);
}
```

The true path transfers a. The false path drops a before the merge.
Both paths can use b. This also
covers extracting an optional guard from a struct with `if let`.
See [Nikhil's decision on #1247](https://github.com/nikhilgarg28/proverb/pull/1247#issuecomment-8273146442).

## Design

Compare the arriving states field by field where the product may be
opened. If a field is moved out on one path and whole on another, end
the remaining whole field on every path that still owns it. Do so after
the path's inner scopes end and before control joins. A whole product
on one path may have to open to expose the corresponding fields. A field
already partly moved is never dropped as a whole. Apply the rule recursively
to eligible parts. Retain the ordinary order among different locals and
visit fields within one local in declaration order, descending into each
nested product before visiting the next sibling.

| Paths | Effect |
|---|---|
| Take `x.s.a` or take nothing | Drop `x.s.a` on the second path. Keep `x.s.b` and other siblings. |
| Take `p.0` or take nothing | Drop `p.0` on the second path. Keep `p.1`. |
| Take b then a or take neither | If a is declared before b, drop a then b on the second path. |
| Take `x.s.a` or take all of `x.s` | For a pair of fields a and b, the first path drops `x.s.b`. After the merge `x.s` is gone on both paths. |
| Take a or take b | Drop b on the first path and a on the second. Neither survives. |

A use of the missing field after the merge is rejected until it is
initialized again. A remaining `!Discard` field cannot be silently
consumed. A field behind `&mut` must agree on both paths. An outstanding
borrow that prevents the drop or an absent permission needed by `drop`
also makes the merge invalid. No new way to open a product is introduced.

[Nikhil’s decision](https://github.com/nikhilgarg28/proverb/pull/1252#issuecomment-8275509740) makes every `break` merge fields as an `if` does.
For example, `loop { take(s.a); break; } show(&s.b);` leaves b available
and a unavailable. The proposed rule includes `try` blocks. Elaboration
lowers a `try` block to a loop that runs once. A failing `?` and normal
completion reach the same exit. Nikhil’s decision card named only loops.
Accepting this RFC would confirm the rule for `try` too.

Under this proposal, exits merge as for whole locals. For example, two breaks,
one after taking a and one leaving it whole, require a drop on the latter
exit. An implicit loop exit participates when it reaches that same merge.
A `continue` or ordinary back edge must instead satisfy the loop head,
including the initial entry. It cannot use an exit drop to leave a field
missing that is required at the head. Replacing it before continuing works.
Paths that return do not enter the merge.

### Examples at the exit

Here `take` consumes a guard, `show` borrows it, and s owns guards a and b.

| Body | Result |
|---|---|
| `loop { take(s.a); break; } show(&s.b);` | Accepted. Only b remains. |
| `loop { if c { take(s.a); break; } break; } show(&s.b);` | Accepted. The second break drops a. |
| The same two breaks with a linear a | Refused. The second break still owes a. |
| `loop { if c { take(s.a); break; } take(s.b); break; }` | Accepted. Drop b on the first path and a on the second. |
| `let x: Option<u32> = try { let v = o?; take(s.a); v }; show(&s.b);` | Proposed for acceptance. A failing `?` drops a. |
| `loop { take(s.a); continue; }` | Refused. The next iteration needs a. |

## Rules

| Rule | Examples |
|---|---|
| `values.open.join` | `litmus-packages/field-joins/sibling.accept.json`, `litmus-packages/field-joins/linear.reject.json` |
| `core.check.join` | `litmus-packages/field-joins/break.accept.json`, `litmus-packages/field-joins/split.accept.json`, `litmus-packages/field-joins/linear-break.reject.json`, `litmus-packages/field-joins/opposite.accept.json`, `litmus-packages/field-joins/missing.reject.json` |
| `core.check.loop` | `litmus-packages/field-joins/try.accept.json`, `litmus-packages/field-joins/continue.reject.json` |

These are design fixtures. The build must test ordinary Drop and linear
fields separately and compare destruction on each path in both C profiles.

## Interactions

Elaboration emits the required drops before each break. Core checks
the resulting states independently. In `core.check.join`, remove the
exception that excluded a loop exit from the common partial shape rule.
In `core.check.loop`, collect every break targeting this exit and check
the continuation in their merged state, even for one break. A whole
component gets a fresh logical variable of its snapshot type. A missing
component cannot be read. Breaks cannot assert their own resulting shape.

An inconsistent nonplain shape without the required drop fails checking.
The existing exception for differing plain shapes still makes the local
unavailable. Entry and `continue` keep the existing head check. The rule
for listing only written fields of a whole local is unchanged. No runtime
flag or new borrowing assumption is needed.

## Alternatives

Requiring exact agreement rejects ordinary conditional moves. Tracking
the difference at run time would require a flag and postpone cleanup.

## Prior art

Rust tracks conditional initialization with a drop flag. If a field stays
in place, Rust drops it when the enclosing scope ends. I ran this with
the printing guard from [RFC 0236](https://github.com/nikhilgarg28/proverb/blob/81faf74915/design/rfcs/0236-ignored-enum-fields.md).

```rust
fn take(_g: G) {}
fn branch(c: bool) {
    let s = (G('A'), G('B'));
    if c { take(s.0); }
    print!("|");
}
```

Rust printed `A|B` for true and `|AB` for false. Under this proposal
both paths give `A|B`. On the false path A drops before the bar at the
merge. B still lives to the end of the function.

The whole-local exception in [chapter 3](../../spec/03-values-and-places.md)
already ends a value on the incoming path that still owns it. This
proposal applies that exception to a smaller place within a product.

## Unresolved questions

The [decision issue](../../issues/field-joins.md) asks for approval of the
wording, including the extension to `try`.
