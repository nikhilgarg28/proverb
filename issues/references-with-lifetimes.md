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
   `using x.lend() as r { .. }`.
2. **The core's rule for joins.** *Recommended:* a hold that every path to a join
   released isn't in force after it. Without the rule, a borrow used in one branch lasts
   to the end of the whole `if`, and the usual "look up, insert if missing" is refused. This is
   a change to what is trusted, and the Lean model has to have it first.
3. **`&Alive`.** *Recommended:* a lifetime in a signature implies it. This changes
   `life.alive-explicit`, which wants it written.
4. **Names of places.** *Recommended:* `let s = &mut x;` also ends after its last use. This
   changes `values.alias.extent`. The alternative keeps those to the end of the block, and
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
