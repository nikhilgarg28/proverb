# RFC 0032: Clearing a plain place

- **Status:** proposed
- **Issue:** issues/core-clear.md
- **Supersedes:** none

## Summary

Core gains one statement, `clear p`. It ends the value of a plain place
with no action and leaves the place moved-out. Elaboration writes an
overwrite `p = e` of a plain place as `clear p; p := r`, the same shape as
the overwrite of a non-plain place, `drop<T>(move p); p := r`.
`core.check.assign` stays as it is: `p := r` writes only a moved-out place.

Accepting this authorizes the rules `core.check.clear` and
`elab.overwrite` (spec chapter 34, proposed), replacing the `p = e;` row
of the elaboration table with `elab.overwrite`, and the matching edits to
chapter 13 that chapter 34 lists (the grammar, `core.dyn.erasure`,
`core.ctx.own`, `core.check.static`). No existing decision
changes. Nothing here is implemented or run; the examples are paper
examples until the build PR.

## Motivation

```
fn f() -> u32 {
    let mut x: u32 = 1u32;
    x = 2u32;
    x
}

fn set(r: &mut u32) {
    r = 5u32;
}
```

Today neither function has a chapter 13 translation. `core.check.assign`
requires `G(p) = _|_`, and the elaboration table says an overwrite is "the
drop of `p`'s old value, then `p := r`", where the drop of a plain value
is nothing. So after the drop `x` is still whole, and `x := 2` is
rejected. For a local, elaboration could write `end x; var x: u32; x := 2`,
but that changes which local later code names and does nothing for `r`
or `p.x`: a field or a `&mut` parameter of a plain type cannot be written
at all. Every counter in a loop, every field update and every write
through a `&mut` parameter needs this.

## Design

```
var x: u32; x := 1;
clear x; x := 2;          // x = 2
return (copy x; )
```

```
fn set(r: &mut u32) {
    clear r; r := 5;      // r = 5
    return ((); )
}

struct Point { x: u32, y: u32 }
var p: Point; p := Point { x = 1, y = 2; };
unpack p; clear p.x; p.x := 3;      // p.x = 3
pack p using (); ..
```

`clear p` accepts what `end` accepts of a local, applied to a place:

- a moved-out place, including a plain local unavailable after a join
  (then `clear` changes nothing);
- a whole place of a plain type;
- an open place whose enclosing obligation was explicitly consumed and
  whose fields are moved-out or whole and plain. An outstanding `!Discard`
  obligation always rejects, so `unpack t; clear t` cannot lose it.

The place must be *clearable*: a local or a field of one, rooted in an
owned local, a by-value parameter, a `&mut` parameter or a `&mut` hold
name. Statics, element and range places, and places rooted in a `&`
parameter or `&` hold name are not. It must not be used against a hold in
force (`core.check.hold`). After it, `G(p) = _|_`, and the next statement
is usually `p := r`. Facts in `L` about the old value stay true; they are
about a value, not a place.

`end x` keeps its meaning: the local leaves scope. `clear` never removes a
local. Elements are not cleared: `elab.element` writes an element through
a call of `replace`, unchanged, and `core.check.element` keeps saying an
element is never the target of `:=`.

### Why a separate statement

The owner chose this over widening `core.check.assign` to accept plain
places (issue `core-clear.md`, C1). Both have the same meaning for a plain
place. With `clear`:

- `p := r` keeps one meaning, initializing an empty place, so its rule
  and proofs are unchanged.
- Every overwrite has one shape, "end the old value, then initialize": `clear`
  for a plain type and `drop<T>(move p)` for a type with cleanup. The
  elaboration of `p = e` differs only in which statement ends the value.
- The point where a value ends is explicit in Core, which leaves room to
  give `clear` more meaning later without touching assignment.

### Name

`discard` is the language's word for a type class (`types.class.discard`),
`end` already means a local leaving scope, `release` ends a hold, and
`vacate` is the memory logic fn `mem.vacate` (spec chapter 9). The owner chose `clear`. It does not
collide with the `clear` methods of std's containers, which are functions,
not Core statements.

## Rules

| Rule | Examples |
|---|---|
| `core.check.clear` | `litmus/core-clear/copy-local-overwritten.accept.prvb`, `litmus/core-clear/field-overwritten.accept.prvb`, `litmus/core-clear/through-mut-overwritten.accept.prvb`, `litmus/core-clear/plain-enum-overwritten.accept.prvb`, `litmus/core-clear/held-overwritten.reject.prvb` |
| `elab.overwrite` | `litmus/core-clear/copy-local-overwritten.accept.prvb`, `litmus/core-clear/field-overwritten.accept.prvb`, `litmus/core-clear/through-mut-overwritten.accept.prvb`, `litmus/core-clear/plain-enum-overwritten.accept.prvb` |

`elab.overwrite` has no rejection example: it is a translation, and the
programs it would reject are rejected by `core.check.clear`, the hold
rules or the drop rules. The existing
`litmus/core-semantics/plain-join-reinitialize.accept.prvb` (a plain
local reinitialized after a conditional move) and
`litmus/values-exclusive/alias-disjoint-fields.accept.prvb` also need
`elab.overwrite` to translate; they keep their citations.

The one surface rejection, `held-overwritten.reject.prvb`, is rejected
through the hold premise and also cites `values.alias.exclusive`, which
rejects it today. The other premises of `core.check.clear` (a static, an
open place with an outstanding obligation, a place rooted in `&`, a
non-plain whole place) are not reachable from a surface program, since
elaboration never writes `clear` there. They are Core-level rejections,
added to `litmus-chapter13/` by the build PR from the Lean model; a design
PR does not touch `lean/`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Plainness is chapter 13's definition. |
| Contracts, logic and proofs | Facts about the old value are unchanged; `gives` with `final` read the new content as today. |
| Ownership and permissions | A place holding a permission is not plain, so `clear` never discards a permission; such a place is opened and its permissions taken first, or dropped. |
| Erasure and runtime behavior | `clear` erases to nothing. `clear p; p := r` lowers to the assignment `p = r` in the IR, so C and Rust output is the ordinary assignment. |
| Modules, compilation and caching | One more statement per overwrite of a plain place. The checker visits each statement once, so the cost is linear in the number of overwrites; not measured. |
| C interoperability | None. |
| Closures | A closure body that overwrites a capture held by `&mut` writes `clear` on it like on a `&mut` parameter (`core.check.closure`). |
| Diagnostics | A rejected `clear` reports through the hold rules (P0307) or as an internal error: elaboration never writes `clear` on a non-plain place. |
| Trust model and Lean model | The Lean CoreSpec relation and executable checker gain the statement first, then the Rust checker; the Lean/Rust differential test covers it. In Lean, `clear` sets only the place's `Content` and leaves its `Access` (including `lent`) unchanged. |

## Alternatives

- **Assign accepts plain places.** `core.check.assign` would accept a
  moved-out or plain place. One statement per overwrite instead of two,
  same meaning. It mixes initialization with overwriting in one rule and
  leaves plain and non-plain overwrites with different shapes.
- **Locals only, through `end` and `var`.** No new rule, but fields,
  `elements and `&mut` targets of plain typesmut` parameters of plain types stay impossible to write.

## Prior art

Rust's MIR writes an overwrite of a type with drop glue as `Drop` followed
by an assignment, or as `DropAndReplace` in older versions, while an
overwrite of a `Copy` type is a plain assignment. `StorageDead` is Rust's
counterpart of `end`. `clear` is closest to the drop of a type without drop
glue made explicit.

## Unresolved questions

None open; C1 and the name are decided (issue `core-clear.md`).

Implementation, once accepted: the Lean CoreSpec relation
(`Rules.lean`) and executable checker (`Exec.lean`) gain `clear`, with
accept and reject cases in the chapter 13 litmus export; then the Rust
chapter 13 checker and its JSON form; then elaboration writes
`elab.overwrite`; erasure drops `clear`. The Lean/Rust differential
test over `litmus-chapter13/` checks the two checkers agree.
