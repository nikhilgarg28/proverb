# A memory cell does not record the exact type of its value

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, who accepted RFC 0166 in the project thread "Design how consts should behave"
- **Blocks:** nothing
- **Rules:** `mach.model`, `mach.type`, `core.type.logical`

## What is accepted

Typed memory keeps a record of each stored value: `foundation::typed::Rec`. It
holds the value as proofs see it, the type of that, whether the value may be
copied, and its size. It does not hold the type that the value was stored with.

Proofs see less of a type than there is. `Snap<Snap<u64>>` is `Snap<u64>`, so
these two are one type to them, and both take 8 bytes:

```proverb-loose
(u64, Snap<u64>)      // the bytes are the first part
(Snap<u64>, u64)      // the bytes are the second part
```

So a value of the first type and one of the second can have the same record. A
claim to a cell says what record it holds. With equal records,
`Holding::exchange` turns the claim to a cell of the one type into a claim to a
cell of the other. The value that is then taken out has the right model and the
wrong bytes:

```proverb-loose
let read = forged.both.1;
prove!(read === 7);          // accepted
read                         // the program exits with 20
```

[claim-to-another-type.reject.prvb](../litmus/machine/claim-to-another-type.reject.prvb)
is the program. It calls public functions of std and of `foundation`, and
nothing in it is `trusted`. The compiler accepts it, on main as of 11b7d657c4.

## It is not only about bytes

A right says in its type what it is a right to. That part of the type is lost
too, also when the declaration keeps its fields to itself:

```proverb-loose
pub struct Token<n: Nat> { .. }    // a right to the number `n`
```

The records of a `Token<5>` and of a `Token<7>` are one record. So a program that
has one of each can store the `Token<5>`, exchange the claim, and take out a
`Token<7>`: two rights to 7 from one
([claim-to-another-number.reject.prvb](../litmus/machine/claim-to-another-number.reject.prvb)).
The same goes for two types that the type checker tells apart by an argument that is
one type to proofs, such as `ModelOf<Wrap<usize>>` and `ModelOf<Wrap<u64>>` on a
64-bit target
([record-for-another-model.reject.prvb](../litmus/machine/record-for-another-model.reject.prvb)).

std's `Grant` was not turned into one for another address this way. Its field is
a claim whose type names the address, and the search finds no proof that two
such fields are equal. That is luck, not a rule.

## Where it comes from

The Lean model of memory puts the type in every record
(`Rec.ty` in `lean/Proverb/Machine/Mem.lean`), and its proofs use that. The rule
`mach.model` says that a record holds "that value's logical part", and the
library follows the rule. The rule and the model disagree.

[RFC 0112](../design/rfcs/0112-sizes-known-to-proofs.md) answered the same mistake
for sizes ([issue](layout-from-a-snapshot-type.md)): a layout was looked up by the
type that proofs see.

## What an answer must do

- Refuse the programs above, each a rejected example.
- Keep what is true: values of one type, with arguments that are provably equal,
  still have one record.
- Keep std and its proofs, among them the arenas and the containers.
- Cost next to nothing at compile time in programs that store no value in memory
  of their own.

## Log

### 2026-12-26, found by the second review of RFC 0161
The reviewer found it with a `Static<u32>` and a `u32`. It does not need `Static`.
Both programs were run on the compiler of that day.
[RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md) has the proposal.

### 2026-12-26, a rule of the RFC corrected at the start of the build
The rule for tuple types made a whole part a function of the parts that it names. All
functions on a type without values are equal, so `Vec<(v: Void, S::Inside<{v}>)>` would
have had one exact type for an `Inside` of `u32` and for one of `u64`. Now only the values
among the arguments are such functions. A small model in Lean proves that different types
then have different exact types.

### 2026-12-26, RFC 0166 accepted
The owner accepted it at 15:44Z, on a card that said what stops working: a claim that names
a stake of the `Heap` can no longer go through generic functions such as `?`. The build is
in two pull requests, first the record (`mach.type`) and then models as arguments
(`core.type.logical`).
