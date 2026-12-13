# RFC 0067: Core writes a place that holds a value

- **Status:** accepted
- **Issue:** issues/replace-in-place.md
- **Supersedes:** none

## Summary

Core gains one right-hand side, `replace(&mut p, o)`. It evaluates `o`,
writes it into the place `p`, which must hold a whole value, and has the
value `p` held before as its own. `x := replace(&mut p, o)` therefore moves
the old value into `x`; Core itself still never drops. Elaboration lowers
`v[i] = e`, `v[i].f = e`, and a write to a payload binding of a `match` on a
`&mut` enum through it, and then ends the old value as it ends any value.

Accepting this RFC adds `core.check.replace` and revises, in chapter 13,
`core.syntax.statements` (the form), `core.check.element` (an element's
whole also changes by `replace`), `core.check.case` (a write ends a payload
fact about any place it may meet, at any index), `core.ctx.own` and
`core.ghost.homes` (`replace` moves holdings), and `core.dyn.steps` (the
run-time table). The `core.check.case` revision closes a gap that existed
before this RFC: a call passing `&mut a[i]` left a `case` fact about
`a[j]` standing although `i` and `j` may be one index. `values.element.move`
gains one sentence on the order: the new value is written, then the old one
is dropped.

The owner chose a Core form over lowering through `std::mem::replace` on
2026-12-12 in the thread "Port erasure and codegen to new Core" (decision
R1 of the issue) and was told it would be built at once; this record
follows that build. The rule, its Lean model, the Rust checker, erasure and
elaboration are on `claude/project-thread-ql41c5`, pending acceptance of
this record; what was run is listed under Unresolved questions.

## Motivation

```
fn main() -> u32 {
    let mut a: [u32; 3] = [1, 2, 3];
    a[1] = 5;
    a[1] + a[0]
}
```

Before this RFC the chapter 13 path refused `a[1] = 5` ("an assignment
through this place is not supported yet"). Core's `:=` needs a moved-out
target, and an element is never moved out, so an element could only change
by a call that takes it by `&mut` (`core.check.call.part`). The same held
for a payload binding of `match o { Some(x) => x = 5, None => {} }` with
`o: &mut Option<u32>`. Lowering through a call of `std::mem::replace` works
but costs a call and a copy through the type record in development builds,
states the new content only through the callee's contract (one more search
step per write), and makes assignment depend on a library function.

## Design

```
var a: [u32; 3];
a := [1, 2, 3];
var o: u32;
o := replace(&mut a[1; t], 5);      // o = 2; a's content is [1, 5, 3]
```

`replace(&mut p, o)`:

1. evaluates `o`, then the index operands on `p`'s path (as Rust evaluates
   the assigned value before the place);
2. then needs `p` whole, of a sized type that is not logical, and writable:
   rooted in an owned local, a `&mut` parameter or hold name, or an
   exclusive yielded component, not rooted in a static, and not used
   against a hold in force; `o`'s type converts to `p`'s type;
3. has `p`'s content at that point as its value, and leaves the state the
   write a call makes through `&mut p` leaves (`Writes`): for an element,
   the parent's list with that element changed (`List.modify`); for a
   payload fixed by `case &mut` or made usable by `select`, the enclosing
   value; variant facts about every place `p` may meet are forgotten.

`o` is evaluated first so that the old value is the one after any move `o`
makes; a value moved out of `p` itself would make `p` not whole and the
form is rejected. At run time it reads `p`'s cells, then stores `o`'s.

Elaboration: an assignment whose target is a local or a field path of one
keeps today's lowering (drop the old value, then `:=` into the moved-out
place). Any other target (an element, a place under one, a payload) lowers
to `t := replace(&mut p, o)` into a fresh temporary `t`, which is then ended
as a local is: dropped if its type has drop glue, rejected by Core if it is
linear (P0311, as for a field). The old value is dropped after the write,
where a field's old value is dropped before (`values.open.assign`): a field
can be moved out, an element cannot (`values.element.move`), so an element
has no moment without a value. The order is not observable: the old value
is a value of its own, not a borrow of `v`, so its drop cannot reach `v`'s
storage, and a drop that aborts ends the program either way.

In a shared (development) body, a place of a generic type is replaced by
two byte copies through the type record, as any generic assignment is: the
old bytes out, then the operand's in. Writing a whole payload `p@V` (not a
field of it) is not supported by erasure yet, as for `:=`.

## Rules

| Rule | Examples |
|---|---|
| `core.check.replace` | `litmus/core-semantics/element-replaced.accept.prvb`, `litmus/core-semantics/element-replaced-generic.accept.prvb`, `litmus/core-semantics/payload-replaced.accept.prvb` |
| `core.check.case` | `litmus/core-semantics/payload-replaced.accept.prvb` |
| `core.check.element` | `litmus/core-semantics/element-replaced.accept.prvb` |
| `core.syntax.statements` | `litmus/core-semantics/element-replaced.accept.prvb` |
| `core.dyn.steps` | `litmus/core-semantics/element-replaced-generic.accept.prvb` |
| `values.element.move` | `litmus/values-element/assign-element.accept.prvb`, `litmus/values-element/assign-linear-element.reject.prvb` |
| `core.ctx.own` | `litmus/core-semantics/element-replaced.accept.prvb` |

`core.ctx.own` and `core.ghost.homes` change only to list `replace` among
the steps that move holdings, and `core.check.element`,
`core.syntax.statements` and `core.dyn.steps` only to name the new form;
no source program shows a home, and their rejections are those of
`core.check.replace` below. The `core.check.case` revision's rejection is a
Core case (a `case` fact about `a[j]` after a write to `a[i]`): no source
program reaches it, since the type checker keeps a payload binding from
outliving a write that may change its variant (`values.match.assign`).

There is no source rejection example of `core.check.replace` itself: the
type checker rejects a write through `&` (P0206) or to a place in use
(`values.alias`) before Core sees it, and a linear old value is rejected at
the end of the temporary (`core.check.end`, P0311), as for a field. Core's
own rejections are Lean model cases (`KernelLitmus.replaceCases`), exported
to `litmus-chapter13/` on the build branch: the element beside the one
written keeps its value; the value is the old element; an uninitialized
place is not replaced; the operand must have the place's type; and a
`case` fact about `a[j]` is gone after a write to `a[i]`.

A source example that proves a fact about the new element
(`prove!(a[1] === 5)` after `a[1] = 5`) does not build yet: proof search
does not compute an element of a written list. That is a search gap, not
part of this rule.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | The new content is stated directly; facts about the old version of `v` stay about the old version, as after a call through `&mut v[i]` |
| Ownership and permissions | Core never drops; the old value, with its holdings, is owned by the target of `:=`, and elaboration ends it. A place of logical type (a permission, a logical trait value) is never replaced; a runtime value holding permissions is, its holdings moving with it (`core.ctx.own`) |
| Erasure and runtime behavior | A load of the old cells, then a store; in a shared body, two byte copies through the type record; no call |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | None new: a linear old value is P0311 as for a field |
| Trust model and Lean model | One rule in `RValOk` (Lean `Rules.lean`), its executable checker (`Exec.lean`), run step (`Run.lean`) and erasure (`Erase.lean`); Rust mirrors it |

## Alternatives

- **Lower through `std::mem::replace` by language item.** No Core change.
  Costs a call and a copy through the type record per write in development
  builds, one more proof-search step per write, and a dependency of
  assignment on the library. Rejected by the owner.
- **Let `:=` write an initialized element after a drop.** Needs a moved-out
  state for an element, which `core.check.element` rules out and which the
  content model (a list) cannot express without a hole.
- **A helper function per element type, written by elaboration.** Costs a
  function per type, with the same call costs.

## Prior art

Rust's MIR has `DropAndReplace` (now `Drop` with a replace target): drop the
old value in place, then write. Proverb writes first and drops after,
because a drop in place would need the element moved out.

## Unresolved questions

None. Built and run on `claude/project-thread-ql41c5`: the Lean kernel
litmus (9 new cases), the Rust core tests against the exported corpus, the
erasure and run differential checks against the Lean model, and source
programs writing array, slice, struct-under-element, generic-element and
payload places, run end to end. Not yet supported by erasure: a whole
payload `p@V` as the replaced place.
