# Choices for sequences, named logical constants and `Vec`

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0020; `Seq` and its lemmas in `std::logical`; `SYS` in `std::alloc`; the model and contracts of `Vec` in `std::vec`
- **Rules:** `logic.seq`, `logic.seq.index`, `logic.seq.total`, `logic.const`, `logic.const.arg`, `logic.const.opaque`, `mem.vec.model`, `mem.vec.failure`, `mod.std.builtin`, `types.param.logical`, `mem.containers`

## Question

[RFC 0020](../design/rfcs/0020-sequences-constants-vec.md) proposes that
`Seq` is ordinary library code, adds the item `logic const`, and gives
`Vec<a, T>` a model and contracts. The table records the choices. Each
blocks the part of `std` its row names.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | How is `Seq` defined? Blocks `std::logical` and every contract over a sequence | A logical type declared in `std::logical` with a private representation, its functions defined and its lemmas proved. Or built in, with operations and lemmas fixed by the specification and assumed by the checker. Or library code with a public representation | The first: nothing about sequences is trusted, and the representation can change |
| S2 | What is `s[i]` where `i` may be out of range? Blocks every contract that indexes | Partial: it carries a proof of `i < s.len()`, a hole that sees the facts of its position (the left of `==>` and `&&`, a `match` arm, the `needs` entries). Or total with a default, which needs every element type to have a value. Or a result that is an option | Partial. A total index into a sequence of an empty type yields a proof of anything |
| S3 | Which functions and lemmas does `Seq` have at first? Blocks nothing; the list grows by ordinary library changes | The eight functions and fifteen lemmas of the RFC. Or a smaller kernel (`empty`, `push`, `len`, `at`, `ext`) with the rest added as clients need them | The RFC's list: `Vec`, ranges and slices use all of it |
| S4 | Do the core's own terms for array and slice content stay in the core? Blocks the build, not the language | The core keeps its simplification of length, element, update and range, and the Lean model proves it agrees with the library. Or the core uses the library's definitions through language items (RFC 0018) | Decide with the build, in the model first. A program means the same either way |
| C1 | How is a fixed logical value named, as `SYS` must be? Blocks `std::alloc`, `Raw<SYS>` and every `Vec<SYS, T>` | `logic const NAME: T = term;`, always with a value, opaque outside its module. Or `const` extended to logical types. Or a logic fn of no arguments allowed as a type argument. Or a form with no value | The first. A form with no value asserts that its type has one |
| V1 | What are `Vec`'s methods and contracts? Blocks `std::vec` | The RFC's table, stated over the model `Seq<ModelOf<T>>`: `push` returns the value on failure, nothing aborts, `clear` only for a `Discard` element. Or contracts over lengths alone | The table |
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

The RFC is `draft`. No fresh-session adversarial review has been done.
