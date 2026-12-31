# Rust's references in the language

- **Kind:** decision
- **Status:** open
- **Blocks:** building references with lifetimes, and moving `std` off `Ref`
- **Rules:** `refs.type`, `refs.write`, `refs.alive`, `refs.end`, `refs.shorter`, `core.check.join.release`

## Question

Should Proverb have references that can be stored, written `&'a T` as in Rust, with
borrows that end after their last use, by the rules of
[RFC 0227](../design/rfcs/0227-references-with-lifetimes.md)? The RFC's text follows
the recommended option of each choice.

## Options

1. **The model.** *Recommended:* one `&` in the language, with lifetimes, and no `using`
   for a borrow. The alternative is today's: `Ref<k, T>` in the library, and
   `using x.lend() as r { .. }`. Accepting this reverses the decision of 2026-12-20 that
   [only explicit blocks lend](../design/decisions/explicit-lending.md), and RFC 0145's rule that only `using` makes a
   lifetime, both for borrows alone. `&T` becomes a type, against `values.modes.syntax`.
2. **The core's rule for joins.** *Recommended:* a hold that every path to a join
   released isn't in force after it. Without the rule, a borrow used in one branch lasts
   to the end of the whole `if`, and the usual "look up, insert if missing" is refused. This is
   a change to what is trusted, and the Lean model has to have it first.
3. **`&Alive`.** *Recommended:* a lifetime in a signature implies it. This changes
   `life.alive-explicit`, which wants it written, and the rules for closures, which want it in a list or a `needs`
   block. For a reference in a type that implements a trait it is still written, as `type Needs`.
4. **Names of places.** *Recommended:* `let s = &mut x;` also ends after its last use. This
   changes `values.alias.extent` and `values.match.assign`, and at least six decided examples that are refused today would be
   accepted. [Chapter 227](../spec/227-proposed-references.md#applying-the-patch) lists them. The alternative keeps those to the end of the block, and
   then two kinds of borrow end by two rules.
5. **A shorter lifetime.** *Recommended:* only where the program says `&'_ r.*`. The
   alternative is to let the compiler shorten by itself, as Rust does.
6. **Writing.** *Recommended:* `r.* = e` through a stored reference, and `x = e` through a
   direct one as today. The alternative is `x.* = e` for both, which changes nearly every
   function with an `&mut` parameter.

## Log

### 2026-12-31, project thread on the language audit

Raised with the draft of the RFC, after a trial of where borrows end
([spikes/borrow-ends](https://github.com/nikhilgarg28/proverb/tree/spike/borrow-ends/spikes/borrow-ends)).
The owner asked for the trial. The owner has decided none of these.

### 2026-12-31, review of the draft by a fresh session

It found 16 problems. It found no way to get a wrong program past the rule for joins. The first draft
would have changed what accessors with two parameters or two results are, added a permission to
trait methods that their trait doesn't have, and missed that a `Drop` can say that it reads a
borrow. It gave a borrow in a loop no place to start in some programs, and refused two branches that each borrow
the same place exclusively. It didn't name five of the accepted rules that it changes. The rules were
rewritten for these. No option above was decided.

### 2026-12-31, second look by the same reviewer

It found most of the 16 fixed, and 15 more points in the rewritten rules. The serious ones: the test for which references are
stored missed lifetimes in bounds and in a trait's parameters, a closure over a reference couldn't be given to an iterator,
and the draft didn't say that decided examples would change. These are fixed in the text. They haven't been reviewed again.
