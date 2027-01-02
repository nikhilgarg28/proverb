# One `Needs` with a lifetime

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil accepted RFC 0245 on 2027-01-02.
- **Blocks:** nothing
- **Rules:** `perm.borrows`, `perm.borrows.entry`, `perm.borrows.again`, `perm.borrows.merged`, `gen.trait.perm.one`, `fn.closure.needs.one`, `values.drop.needs`, `gen.trait.perm.modes`, `perm.merged`

## Question

Once references are types, should a trait state the permissions of its implementations in one type, `type Needs<'a> = (&'a Heap, &'a mut Suspend);`, as
[RFC 0245](../design/rfcs/0245-one-needs.md) proposes?

## Options

1. **Using a group more than once.** *Recommended:* (a) a tuple of references, or a `Needs<'_>`, that is given to a call is borrowed again part by part, for arguments and entries alike.
   Proverb then accepts some programs that Rust refuses. (b) Only for entries of `needs`, which then differ from parameters. (c) Never by itself: the program writes `n.reborrow()`.
2. **One part reads what another changes.** *Recommended:* (a) it stays refused, and the part that reads lists the permission with `&mut`, as today. (b) The core's `Merged` gets a rule for it.
   That is more to trust, and can be added later without changing a signature.
3. **The whole.** *Recommended:* (a) one type, built after references are types. (b) Keep `Needs` and `NeedsMut`. In std (a) takes 666 permission entries to 321, and lets no new programs be written but by choice 1.

## Log

### 2027-01-01, project thread on `Needs` with a lifetime

Nikhil asked whether the traits that state `Needs` and `NeedsMut` can have one `Needs`, now that references are part of the type system, and then for this RFC. Choice 1 was put to Nikhil the
same day, with (a) recommended. None is decided.

### 2027-01-01, Nikhil on choice 1

Nikhil decided that a call may borrow the group again, for arguments and
entries alike, provided this is sound (option a). By hand, lending each part again is what Rust accepts as `f((&*t.0, &mut *t.1))`. The review of the draft is to confirm
it for the two cases that Rust's tuples don't have, a side of a `Merged` and a group that isn't known. Rust has [a project goal](https://goals.rust-lang.org/2026/reborrow-traits.html) to do it for a program's own types.

### 2027-01-01, review of the draft by a fresh reader

By reading only. Lending a group again is sound in principle, and the text left four holes, all closed since: a group that isn't known could be lent twice for one lifetime; a contract's
promise about its parameter could be read as one about the caller's tuple; a local tuple of references had no origins; and the sides of a `Merged` would each have had a final value. It also found that a result can't
name a group's lifetime without a change to the core, so that is gone, that a bound on `NeedsMut` alone had no counterpart, for which there is now `Copy`, and that `?Send` was missing. The counts for std were right.

### 2027-01-01, second look by the same reader

It found no way to get two exclusive borrows, or to keep one past a call, with the new text. That is by reading and not a proof. Two gaps were left: a parameter whose type is unknown in a trait and known in an implementation had two
meanings, and the bound `Copy` would have needed a change to the core for adapters. Both are changed: the declaration decides, and an adapter isn't `Copy`, as `NeedsMut = ()` fails for one today. Nobody has read these last changes.

### 2027-01-01, Nikhil on choice 2

Nikhil decided that if one side of a `Merged` changes a permission, the
other side must also ask for it with `&mut` to read it (option a). Choice 3
remained open.

### 2027-01-02, PR #1318

Nikhil decided to build one `Needs<'a>` after references are types
(choice 3, option a) and accepted [RFC 0245](../design/rfcs/0245-one-needs.md).
The migration of std and the existing examples follows RFC 0227.

### 2027-01-02, review of the revised rules on PR #1318

By hand, I found no way to obtain two live exclusive references to one
place or keep a group loan past the call. The trait declaration still
governs a parameter when the implementation knows its parts. It cannot
store the group or return a borrow from it. A `Merged` is one place even
when both sides name the same permission, and even a read-only adapter
fails the `Copy` bound. An ordinary tuple can lend into a result, but a
second call cannot reborrow its exclusive part while that result is in use.
This review did not prove soundness or test the translation to the core.
