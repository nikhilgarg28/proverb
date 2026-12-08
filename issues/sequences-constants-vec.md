# Choices for sequences, named logical constants and `Vec`

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0020; `Seq` and its lemmas in `std::logical`; `SYS` in `std::alloc`; the model and contracts of `Vec` in `std::vec`
- **Rules:** `logic.seq`, `logic.seq.index`, `logic.const`, `logic.const.arg`, `logic.const.opaque`, `mem.vec.model`, `mod.std.builtin`, `types.param.logical`, `logic.unfold.application`, `mem.containers`

## Question

[RFC 0020](../design/rfcs/0020-sequences-constants-vec.md) proposes that
`Seq` is ordinary library code, adds the item `logic const`, and gives
`Vec<a, T>` a model and contracts. The table records the choices. Each
blocks the part of `std` its row names.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | How is `Seq` defined? Blocks `std::logical` and every contract over a sequence | A logical struct declared in `std::logical` with a private field, its functions defined and its lemmas proved. Or built in, with operations and lemmas fixed by the specification and assumed by the checker. Or library code with a public representation | The first: nothing about sequences is trusted, and the representation can change |
| S2 | What is `s[i]` where `i` may be out of range? Blocks every contract that indexes | Partial: it carries a proof of `i < s.len()`, a hole that sees the facts of its position (the left of `==>` and `&&`, a `match` arm, the `needs` entries). Or total with a default, which needs every element type to have a value. Or a result that is an option | Partial. A total index into a sequence of an empty type yields a proof of anything. It makes `==>`, `&&` and <code>&#124;&#124;</code> dependent where their right side indexes: the right is checked under what the left supplies |
| S3 | Which functions and lemmas does `Seq` have at first? Blocks nothing; the list grows by ordinary library changes | The nine functions and twenty-one lemmas of the RFC. Or a smaller kernel (`empty`, `push`, `len`, `at`, `ext`) with the rest added as clients need them | The RFC's list: `Vec`, ranges and slices use all of it |
| S4 | Do the core's own terms for array and slice content stay in the core? Blocks the build, not the language | The core keeps its simplification of length, element, update and range, and the Lean model proves it agrees with the library. Or the core uses the library's definitions through language items (RFC 0018) | Decide with the build, in the model first. What is true of a sequence is the same either way; which holes succeed without a named lemma is not |
| C1 | How is a fixed logical value named, as `SYS` must be? Blocks `std::alloc`, `Raw<SYS>` and every `Vec<SYS, T>` | `logic const NAME: T = term;`, always with a value, opaque outside its module. Or `const` extended to logical types. Or a logic fn of no arguments allowed as a type argument. Or a form with no value | The first. A form with no value asserts that its type has one |
| C2 | When are two type arguments that are logical constants equal? Blocks `Vec<SYS, T>` against `Vec<a, T>` | By declaration: the same constant, whatever a module can prove of their values; permission indices stay compared by proof. Or by proof, which makes type equality of runtime types need a proof | By declaration, as `types.param.logical` intends |
| V1 | What are `Vec`'s methods and contracts? Blocks `std::vec` | The RFC's table, stated over the model `Seq<ModelOf<T>>`: `push` returns the value on failure, nothing aborts, `clear` only for a `Discard` element. Or contracts over lengths alone. Methods over slices (`extend`, `as_slice`) are left for when a slice place has a model in contracts | The table |
| V2 | How does `Vec::new` get a buffer pointer without allocating? Blocks `Vec::new` | A function `Ptr::dangling<T>()` whose pointer no permission is ever given for. Or `buf: Option<Ptr<T>>`, at the cost of a test on every access. Or `new` takes an allocator and allocates | `Ptr::dangling`, in an RFC of its own with `mem.model`: it touches cell identity (`mem.cell.identity`) |
| V3 | What is a vector of a zero-sized type? Blocks nothing yet | It allocates nothing and its capacity is unbounded, as in Rust. Or it is rejected until `mem.cell.origin` is built | Defer: decide with the build of zero-sized cells ([zero-sized-cell-identity](zero-sized-cell-identity.md)) |

## Least committal choice

None is made. No accepted rule's text is changed, no decided example is
touched and nothing is implemented. The proposed examples are written for
the recommended options.

## Log

### 2026-12-08, RFC 0020 drafted

Raised with the RFC. The owner asked for the design of `Vec` and `Seq` in
a pull request of its own, ahead of the library code, after the library
work found that no rule defines a sequence's operations and that `SYS`
cannot be declared. The owner had earlier decided that a container takes
its allocator at each call and that there is no `VecIn` (RFC 0003, F16).

The RFC is `draft` until a fresh session has reviewed it.

### 2026-12-08, fresh-session review

A fresh session reviewed the draft and found no rule, lemma or contract
that proves something false. It found that the draft rejected its own
lemma statements and three of its accepted examples, and that four
rejected examples failed for a reason other than the rule they cited. In
answer:

- Each lemma about an element now states the length it relies on first,
  joined by `&&`, so that its index is bounded by the position rule.
- No definition subtracts one `Nat` from another: `pop` is a function of
  its own, with `pop_len`, `pop_push` and `push_pop`.
- `Seq` is a struct with a private field, so that existing field
  visibility is what hides its representation.
- That `==>`, `&&` and `||` become dependent where their right side
  indexes is stated in the RFC and in S2.
- `logic.seq.total` and `mem.vec.failure` are withdrawn as rules: the
  first is library behaviour seen through three lemmas, and the second is
  part of `mem.vec.model`. A logical constant in a logical binding of
  runtime code is allowed, as `model(v)` is, and the example that rejected
  it is removed.
- `unfold!(NAME)` is listed as a revision of `logic.unfold.application`,
  and equality of constant type arguments is C2.
- `reserve` and `capacity` are stated with the public `Vec::cap`.

Not answered here: how `linear` and the kernel represent a dependent
conjunction is left to the build, and the memory permissions' contracts
that index (`range_at`) need a length fact that chapter 9 does not yet
state.

The RFC is marked `proposed`. The review read the first draft; the
answers above have not themselves been reviewed by a fresh session.

### 2026-12-08, the owner takes the recommended options

Asked for the choices in this table, the owner answered "Okay with all
your recommendations", and confirmed that this covered RFC 0020. So:

- S1: `Seq` is a logical struct of `std::logical` with a private field,
  its functions defined and its lemmas proved.
- S2: an index is partial, and `==>`, `&&` and `||` are dependent where
  their right side indexes.
- S3: the RFC's nine functions and twenty-one lemmas.
- S4: decided with the build, in the model first.
- C1: `logic const NAME: T = term;`, always with a value.
- C2: constant type arguments are equal by declaration.
- V1: the RFC's method table.
- V2: `Ptr::dangling`, in an RFC of its own.
- V3: deferred to the build of zero-sized cells.

The RFC's status stays `proposed`. The owner has not asked for its
acceptance to be recorded, and the answers to the fresh-session review
have not themselves been reviewed.
