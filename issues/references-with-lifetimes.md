# Rust's references in the language

- **Kind:** decision
- **Status:** closed
- **Closed by:** `design/decisions/rfc-0227-accepted.md`
- **Blocks:** building references with lifetimes, and moving `std` off `Ref`
- **Rules:** `refs.type`, `refs.value`, `refs.alive.trait`, `refs.fn-pointer`, `refs.end`, `refs.final`, `core.check.join.release`, `core.check.fn-address.lifetime`

## Question

[RFC 0227](../design/rfcs/0227-references-with-lifetimes.md) gives Proverb one kind of reference, `&'a T` and `&'a mut T`, with
Rust's meaning. The owner agreed to that direction on 2026-12-31, with no public `Ref` for now. The owner agreed to the recommended option of each of its six choices and accepted the RFC on 2027-01-01.

## Options

1. **The core's rule for joins.** *Recommended:* a hold that every path to a join
   released isn't in force after it. Without the rule, a borrow used in one branch lasts
   to the end of the whole `if`, and the usual "look up, insert if missing" is refused. This is
   a change to what is trusted, and the Lean model has to have it first.
2. **The core's rule for function pointers.** *Recommended:* a pointer type may bind lifetimes, and a call lends their `Alive`. Without it, `fn(&Pair) -> &u32`
   has no pointer, which is so today. This also changes what is trusted. It can come later than the rest.
3. **`Alive` in generic code.** *Recommended:* each type has a hidden companion `Live`. A generic function borrows that of its type parameters, and a trait's method that of `Self`. The alternative is `type Needs`, written by the author of each
   trait. Then a trait whose author didn't think of references can't read through one.
4. **What a borrow ends with.** *Recommended:* a permission that comes to exist when the reference is given up (`refs.final.rules`), in place of
   `life.final` and `logic.final.pending`, which are accepted and not built. It is new trusted library code and no new core rule. The alternative keeps those two rules, and has the core track every
   term that depends on a final value. Without either, nothing is known of a place after a stored `&mut` to it.
5. **Still the same reference.** *Recommended:* the compiler sees from a function's body that it leaves a stored `&mut` alone, and adds that to the function's interface (`refs.final`). The core checks it. Then a place
   is still known after `w.write(1)` on a `Writer` that keeps a `&mut` to it. A change to the body can take that fact from callers. Where the caller doesn't know the body, as with a type parameter, a trait's method may promise it with `alias!(final!(self), self)`. The alternatives: the author writes `alias!` everywhere, on nearly every method of such a type; or a field is
   declared fixed, so that no method can put another reference there. Then trait methods need no promise, but two such values can't be swapped or assigned whole, which Rust allows.
6. **Two places as one tuple.** *Recommended:* `(&mut a, &mut b)` is a tuple of two references, as in Rust, and is no longer taken where a `&mut (A, B)` is wanted (`values.place.tuple`). `std` never uses that form. Its use is in compiled closures, where the
   compiler can go on making it. It can't work for every function: a stored `&mut (A, B)` is one address, and the two places lie apart. So adding a line that stores the parameter would break callers. This takes the written form out of RFC 0136 too, which is accepted and not built. About 30 example programs use it.

These follow from one kind of reference, and change accepted rules or decided examples:

- A bare name of a reference is the reference. Bodies that use the value write `*x`.
- `let s = &mut x;` ends after its last use. At least six decided examples that are refused today would be
  accepted. [Chapter 227](../spec/227-proposed-references.md#applying-the-patch) lists them.
- Any `&` lends. This reverses the decision of 2026-12-20 that
  [only explicit blocks lend](../design/decisions/explicit-lending.md), and RFC 0145's rule that only `using` makes a
  lifetime, both for borrows alone.

## Log

### 2026-12-31, project thread on the language audit

Raised with the draft of the RFC, after a trial of where borrows end
([spikes/borrow-ends](https://github.com/nikhilgarg28/proverb/tree/spike/borrow-ends/spikes/borrow-ends)).
The owner asked for the trial. The owner has decided none of these. The options were then others than the ones above: the model, the rule
for joins, implied `&Alive`, the end of names of places, an explicit `&'_ *r`, and two ways to write through a reference.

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

### 2026-12-31, the owner on the direction

The owner asked how deep the adoption goes, and whether `Ref` should stay for special uses. The proposal was one kind of reference and no public `Ref` for now. The owner answered
"Yes please do that", and asked whether functions and closures need lifetimes in their types too. The RFC was rewritten for this, with `refs.closure` and `refs.fn-pointer` for the
question. The explicit `&'_ *r` and the second way to write are gone.

### 2026-12-31, a mistake found while rewriting

A first design for the final value made "the borrow ended with `v`" a proposition that is known only once the reference is given up. With `logic.choice` that is still
a contradiction, since logic can define a value from it early. The design with a permission came from this.

### 2026-12-31, the spelling

The owner: "we should move over to rust syntax for pointer dereference and broader deref trait". [RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201) proposes it, and this RFC writes `*r`.

### 2026-12-31, review of the rewritten text by a fresh session

It found 11 problems. By reading the rules as they stood, four could prove something false or use an ended borrow: nothing said that two borrows with equal values are different, so `swap` on two
references gave a false final value; the rule for a part held only for plain fields; a shared part could outlive the exclusive reference in front of it; and a reference could be given up after its lifetime. A `Drop` that
reads a borrow could run in generic code that had no permission for it. The rest refused ordinary Rust: a supertrait's method, a bound on an associated type, a method that lends what a stored `&mut` leads to, a function that
returns a reference that a loop chose, and a best-so-far loop with a local reference. The text now has origins, *Split*, *Freeze* and *Return*, Rust's condition for a part, one `Live` for each type, and a compiled form that depends on the body too.
Nobody has reviewed these changes. No option above was decided.

### 2026-12-31, second look by the same reviewer

Of the 11 problems it found six fixed and five partly, and ten more points in the new rules. The serious ones: a result with a shorter lifetime didn't keep the longer one going, so `r = v.get(); n = 2; *r` was accepted; *Split* was false for a struct
whose fields depend on each other; letting a plain reference go after its lifetime needed a permission that was gone; and two rules were missing without which a method can't return a part reached through a stored `&mut`. All ten are
changed in the text, or named there as a limit. Nobody has reviewed these changes. The largest limit that this look named: after a `&mut self` method on a value that holds a `&mut`, nothing is known of the borrowed place.

### 2026-12-31, first trials of the risky parts

Final values with origins work by hand for two borrows at once, for methods on what holds a reference, and for a returned part. Choice 5 came from this, and removes the largest limit above. The rule for joins was put in a copy of the Lean model, with
22 programs, and proved sound there for a small language. The RFC's section "What has been run" has the details. Nobody has reviewed these changes, and no option was decided.

### 2026-12-31, the owner on trait values and on choice 5

The owner is "less excited about exposing `dyn Trait` and will prefer Any/Some types for now". The RFC now keeps `Any` and `Some`, with a lifetime as a bound of `Any`'s binder. On "still the same reference" the owner asked for a few options. Choice 5 has them. None is decided.
The owner agreed to begin with the risky parts, of which nothing is merged.

### 2026-12-31, the last trials of the first milestone

Final values work by hand for a walk along a list. The rule for function pointers has a proof in Lean that a call through a pointer does no more than the direct call. Looking at the names in that proof showed
that today's rules for pointers without lifetimes are unsound in the core: a pointer's type could name a parameter of the function, and a call could put an argument in for a name of the caller. That is fixed apart from this RFC.
Not done: a cheaper form of a borrow, and *Freeze*, *Return* and *Through*.

### 2026-12-31, the owner on how to write "the same reference"

The owner found `kept!` unclear, asked for one short word, and asked whether a logical binding is enough in place of a name for the origin. It is: a snapshot has the origin in it. `same!(a, b)` is the suggestion now. By hand, a loop with
such a snapshot as its invariant is accepted, and refused if the loop swaps the reference. If the struct lies behind a `&mut`, today's proof search misses the step unless the struct is moved to a local first. That is to be looked into. Not decided: the word, and choice 5.

### 2026-12-31, the owner picks `alias!`

The owner prefers `alias!` to `same!`, since two exclusive references to one place can't both be usable. The text now has it, for the same borrow and not the same address, because of reborrows, values of size zero, and `&`. The owner had
also assumed that the compiler finds the fact from a body without its being written, as recommended in choice 5. That was said in passing, so the choice stays listed until the owner accepts the RFC.

### 2026-12-31, a deep review of the RFC and of the build plan by two fresh sessions

The owner asked for a build plan, and for a deep review of the plan and the RFCs. The review of the rules found two that would accept a false proof if read literally, both checked against the accepted chapters. A write through a stored `&mut` didn't
count as a write of the struct that holds it, so a proof in a sibling field stayed believed. And `final!(r)` of a reference that the function stored for its caller could be proved at the return, though the borrow went on. Three gaps would have stopped the build:
no lifetime for a result that comes from a constant or a permission, `Alive` implied for logic fns and for functions that run after a lifetime, and two answers to what a `Drop` borrows. It also found missing rules: comparisons of references, `alias!` in a trait
that a type without a `&mut` implements, assignments, temporaries. The review of the plan found `values.place.tuple` (choice 6), `ops.pat.modes`, `thread.scoped`, and the decision of 2026-12-19 on the model of `RefMut`, which this RFC reverses.
All are changed in the text or named there. The reviewer found nothing wrong with the join rule, the pointer rule, or final values as permissions.

The same two sessions then read the changes. Two of the new rules were again false if read literally. A function could return one part of a reference, store another, and still promise the final value of the whole. And a borrow of "a literal" could have any lifetime, also a `&mut`, and
also an array with a parameter in it. Both are fixed, with an example each. Also changed: the rule *Return* now covers calls whose result has no part of the reference, a scoped thread's lifetime is shorter than each that the job uses, a permission in a `needs` block is no reference, and choice 6 is
now recommended as Rust has it, because `std` doesn't use the other form.

### 2026-12-31, a third session on the last fixes

It read the four rules that had been changed because they would have accepted a false proof. *Return* with `final!`, and `alias!`, were right in substance. Two were still wrong. A closure could list a fact about a captured `&mut`, write through it, and still believe the fact at the next call. A constant that only the running program knows, as one of a
hidden type, could be borrowed for any lifetime, though it lies in a frame. It also found that the attribute `OnlyDrops` was of no use to `std`: `Vec::drop` calls `clear`, which would have needed the `Live` that the attribute takes away. And a sentence added in the round before refused two of the RFC's own examples. All are changed, and the four
missing patch rows are there. 
The same session read them and found one more false proof: by the new definition, a `&mut` itself didn't "hold a `&mut`", so `alias!` was true for any two of them. It also found that `OnlyDrops` has to name the type parameters, since `Vec::drop` uses its allocator, and that `Outlasts` has to follow it. Statics with cells had lost their lifetime. These are changed. The
pattern is clear: rules in words that nothing executes go on having such mistakes. So the trials of step 0 write them in the core's model, where a mistake shows.

The same session read the last changes and found no sentence left that accepts something false. Two small gaps are closed: with `OnlyDrops`, a type keeps the `Alive` of its own lifetimes, and a permission in the result may mention `final!` in both places that speak of it.

### 2026-12-31, the trials of step 0

They ran on `spike/lean-drop-lifetimes`, and nothing of them is merged. None changes the design.

- `Live` works on a slice of `std` written by hand, iterators and closures included. It adds about 76 µs for each generic function, by estimate 2 to 3% for `std`.
- Letting a value go needs no change in the core.
- The rules for final values never contradict each other, by a proof in Lean about a small machine.
- A much cheaper stored borrow wasn't found.

Two bugs of today's compiler turned up that have nothing to do with references. The RFC's section "What has been run" names them, with what the trials leave out.

### 2027-01-01, the owner makes the six choices

"All look good", to a list of the six with their alternatives: the recommended option of each ([decision](../design/decisions/references-as-in-rust.md)). On `alias!`, the owner added that it may be written anywhere, is an error if it can't be proved, and that the compiler still tries where it isn't
written ([decision](../design/decisions/alias-may-be-written-anywhere.md)). The warning for a type without a `&mut` is gone.

The owner also asked whether function pointers with lifetimes work with C. Callbacks do, and their C type stays the same. The text said nothing about `extern fn`, and there was a gap: a library that keeps a context after the call could get one with a borrow in it. `refs.fn-pointer.extern` is new, and refuses that.
Accepting the RFC is still open.

The third session read these changes. It found nothing that accepts something false. Two sentences refused too much: a callback's `needs` block may name a lifetime of the import, as the decided example `loan-used-by-workers` does, and `alias!` may follow from what a callee promises. Both are changed. All of this is by reading.

### 2027-01-01, accepted

"Yes I do, start the impl." The owner accepted this RFC and RFC 0229, and the rewriting of about 1,900 decided programs to the new syntax.
