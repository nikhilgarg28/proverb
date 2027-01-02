# Fixed layouts and transmute

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0111
- **Blocks:** reading a value from bytes and writing one as bytes; wire and file
  formats; reusing memory at another type
- **Rules:** `mach.value`, `mem.layout`, `trust.layout`

## Question

How does a type promise where its bytes are, and when may a value of one
type be read as a value of another? RFC 0111 is the answer. It needed
these choices.

| # | Question | Recommendation | State |
|---|---|---|---|
| T1 | How `#[repr(C)]` relates to `extern struct` | `#[repr(C)]` fixes the layout only; `extern struct` keeps meaning that layout and permission to cross to C | the owner agreed, 2026-12-23 10:10Z |
| T2 | Which types may be transmuted | A type opts in with a derive, which refuses padding, pointers, logical data, `Drop` and linear types | the owner agreed, 2026-12-23 10:11Z |
| T3 | What `transmute` asks of its caller | Always equal sizes and a proof that the bytes are a value of the target, which the compiler usually finds | the owner's choice, 2026-12-23 16:34Z |
| T4 | How an enum fixes its tag | `#[repr(u8)]` without payloads, `#[repr(C, u8)]` with them, and tag values written in the declaration | the owner agreed, 2026-12-23 16:35Z |
| T5 | Whether `align(N)` and `packed` are in scope | `align(N)` yes, `packed` no | the owner agreed, 2026-12-23 16:42Z |
| T6 | Whether a borrow can be viewed at another type | Yes, in this RFC, both `&` and `&mut`, when the alignment of the types allows it | the owner agreed, 2026-12-23 16:42Z |
| T7 | Whether proofs know the target's byte order | Yes, as they know its pointer width | the owner agreed, 2026-12-23 16:43Z |
| T8 | How the compiler finds the proof of T3 | Two steps of a hole, from the type's traits: any bytes for `FromBytes`, and the condition on the number for `bool`, `char` and tag-only enums | the owner agreed, 2026-12-23 16:45Z |
| T9 | How a call of `transmute` gets its types | A method whose target is written or comes from the context, `let x: f32 = n.transmute()`; RFC 0003 is corrected, since it was only to keep the caller's scope from choosing | the owner's choice, 2026-12-24 05:59Z and 06:12Z |
| T10 | Whether `align(..)` takes a const parameter | Yes, on any struct, as well as a number | the owner agreed, 2026-12-24 03:43Z |
| T11 | What `align(ALIGN)` does where `ALIGN` is not a power of two | A proof sees no `align`, and a program with such a type is not built | the owner agreed, 2026-12-24 05:56Z |
| T12 | Whether a view may give larger elements than its bytes | Yes: a slice view whose length divides, and a prefix view that gives the rest, with a proof or a run-time test | the owner agreed, 2026-12-26 08:58Z |
| T13 | Whether `&T` can become `&W<T>` for a `repr(transparent)` `W` | Yes, wherever `W { f: t }` may be written | the owner agreed, 2026-12-26 08:59Z |
| T14 | Whether arrays and slices of any `T` can be regrouped without a copy | Yes, by value and borrowed, and a slice into chunks and a rest | the owner asked for every case of the audit, 2026-12-26 09:01Z |
| T15 | Whether a struct with a proof can come from bytes | Yes: `#[check(c)]` on the proof field is the run-time test, and the derive proves `c <==> P` | in the draft, open |
| T16 | One view function, or one for each of value, slice and part | One `view` for sized types, slices and `str`, by the number of bytes; a part is cut out first | the owner asked for fewer names, 2026-12-26 22:01Z, and agreed to the list, 22:08Z |
| T17 | How a slice, `Box` or `Vec` of values becomes one of wrappers | `coerce`, `coerce_ref` and `coerce_mut` for newtypes, arrays and slices; `coerce_inner`, a library method, for `Box` and `Vec` | the owner suggested `coerce` apart from `transmute`, 2026-12-26 22:05Z, and agreed, 22:08Z |
| T18 | Values at any address, and values of zeros | Copied out with `as_array` and transmuted; `zeroed` for types that derive `Zeroable`, which may hold absent pointers | the owner agreed to the list, 2026-12-26 22:08Z |
| T19 | How generic code uses a `T` it knows to be `f32` | `same_type<T, f32>()` at run time, then `coerce` | the owner agreed, 2026-12-26 22:08Z |
| T20 | How a union that stores its own tag is read | A method `common` of a `repr(C)` union reads bytes that are data in every variant, and a pointer as its address | the owner agreed to the list, 2026-12-26 22:08Z |
| T21 | Tagged pointers | `Tagged<T, MASK>` keeps a number in the bits of `MASK`; no pointer comes from a number | the owner agreed to the list, 2026-12-26 22:08Z |
| T22 | How an owned buffer changes its type | `recast` on the permission to the cells, and `Box::recast` and `Vec::recast` over it | the owner agreed to the list, 2026-12-26 22:08Z |

## What earlier decisions settle

- Field order and offsets of a type with no `repr` are not promised
  (`default-layout-opaque`). Its size and alignment are known to proofs
  (owner, 2026-12-23).
- An integer never becomes a pointer, and a pointer's bytes are not known to proofs
  (`mem.model`, `types.ptr`).
- Proofs hold for the selected target (`types.target.proofs`).

## Log

### 2026-12-23, project thread "Design repr and transmute"
Raised with the draft of RFC 0111. The owner asked for `repr(C)` and
similar so that transmute can be proved.

### 2026-12-23 10:10Z, the owner on T1
Both stay. `#[repr(C)]` fixes the layout of any struct, and `extern struct`
means that layout and that its values may cross to C.

### 2026-12-23 10:11Z, the owner on T2
A type can be transmuted only when its author derives it. The other two
answers were any type with a `repr`, and any type whose fields the caller
can see.

### 2026-12-23 16:34Z, the owner on T3
One `transmute`, whose `needs` always asks for the proof that the bytes are
a value of the target. It is usually implicit, as from an integer to a
float. The recommendation had been a second function without the proof for
types that any bytes are a value of. How the implicit proof is found is T8:
at PR 546's head, a hole does not prove `<u32 as Try>::valid(b)` for a trait of
the program's own whose `valid` is `true` at `u32`, since it opens no
definition.

### 2026-12-23 16:35Z, the owner on T4
Rust's forms: `#[repr(u8)]` without payloads, `#[repr(C, u8)]` with them, and tag
values in the declaration. The other two answers were one form for every
enum, and no `repr` on enums with payloads.

### 2026-12-23 16:42Z, the owner on T5
`align(N)` is in and `packed` is out. The other two answers were both, and
neither for now.

### 2026-12-23 16:42Z, the owner on T6
Views of `&A` as `&B` and of `&mut A` as `&mut B` are in this RFC. The other two
answers were `&` only, and a later RFC. The owner was shown `try_view`, which tests a
slice's address at run time, with the choice.

### 2026-12-23 16:43Z, the owner on T7
Proofs know the target's byte order. The other answer was to keep it unknown,
so that only round trips could be proved.

### 2026-12-23 16:45Z, the owner on T8
Both steps. The other answer was only the first, with a library lemma named at
each call for `bool`, `char` and enums. The owner was told that they extend the
closed list of steps in RFC 0104, accepted the same day.

### 2026-12-23, found while the examples were written
- RFC 0104's list needs no change: the two steps go into `logic.hole.laws`,
  which that list already names. The thread that builds RFC 0104 agreed.
- With T7 the owner was shown `prove!(n === 1)` directly after a `transmute` from
  `[1, 0, 0, 0]`. A hole opens no definition, so it needs one line before it
  that names the law `u32::sum_of_bytes`. The text of `bytes.order` has that line, and
  the owner was told.
- `view_slice` needs any bytes to be a value of the target, so that no proof
  speaks of every element.
- `view_all(&mut p)[0].kind = 7`, a write through an index of an accessor's result,
  makes the compiler of PR 463 emit core that its checker refuses (P0907,
  `core.check.clear`). With `let rows = &mut view_all(&mut p);` first, it checks.

### 2026-12-23, a review in a fresh session
25 findings, all answered in the text. The ones that changed a rule:
- For a type over the size limit of RFC 0112, whose size in a proof is 0, the
  laws of `bytes.value` proved `False`. `value`, a function from bytes to a
  value, is now the relation `reads`, and equality of two values read from the
  same bytes asks for `layout_fits<T>()`.
- A generic struct with `align(N)`, or with fields of several types, could get
  `IntoBytes` with padding for some argument. It is now refused.
- `offset_of!` could exceed `usize` in a proof. It is 0 for a struct over the limit.
- `fn.contract.determined` (RFC 0003) refuses a call that leaves out the target
  type. This is T9.
- `mach.model` faults on a load through a view, for want of a record of its type. A
  view is therefore a part of the viewed place, read and written at that
  place's type.
- The condition of a hole's second step was `n === 0 || n === 1 || n === 2` for
  three tags in a row, which `n < 3` does not prove. It is now stated by runs of
  tags.

### 2026-12-23, a second review, of the changed rules
12 findings, all answered in the text. The ones that changed a rule:
- `Option<Line>`, for a struct `Line` of one pointer with `align(64)`, had the size of
  the pointer. An enum has no tag now only if the struct is no larger than the
  pointer.
- `()` could be viewed as an array over the size limit, since a borrow is not a
  value of its type. A program with such a type behind a borrow is now not
  built.
- An enum's payload counts where a derive looks at the fields, so a proof in one
  is refused.
- `layout_fits` counts a variant's payload, since a payload over the limit has no
  bytes while its enum still has a tag. RFC 0112 now says so too, and refuses a
  program with a type over the limit behind a borrow or a pointer.
- The conditions of a hole's second step leave out a bound that the integer type
  gives.

Today's compiler refuses a proof as an enum's payload (P0300), so
`litmus/bytes-class/payload-proof.reject.prvb` stops there until that is built. A
struct with a proof as the payload checks.

### 2026-12-24 03:43Z, the owner on T10
`align(..)` takes a const parameter on any struct, so that a stack block with a
size and an alignment is an ordinary struct. The other two answers were a
type of the library with no bytes that raises the alignment of a struct holding
it, and a special case for the stack block. The thread "Add static and stack
memory blocks" asked, and builds it.

What followed in the text:
- The largest alignment is 2^28 and not 2^29. GCC refuses 2^29 ("exceeds maximum
  268435456").
- `IntoBytes` is refused where only the `align` mentions a parameter. The rule had
  spoken of parameters in the fields' types.
- T11. The build (PR 600) gives such a type its layout without the `align` and says
  nothing. The block type of that PR, its first user, asks for a proof of the
  alignment.
- P0296 is the one code for a `repr` that does not fit its declaration, for `align`
  too. Tags have P0298, `offset_of!` has P0329, and the derives keep P0297.

### 2026-12-24 05:56Z, the owner on T11
A program with a struct such as `Block<4096, 100>` is not built. The other answer
was to ignore the `align`, as PR 600 did first.

### 2026-12-24 05:59Z, the owner on T9
The recommendation had been both types at every call. The owner asked when that is
better, and leaned to a method whose target type can be inferred from what
receives the result, as with Rust's `into`. The draft now has that, and the owner
was asked to confirm the change to RFC 0003 that it needs.

What was tried on the compiler of PR 463:
- A generic method without a contract infers its result type from a binding, an
  argument, the function's result, a field or a later use. With a `needs` or a
  `gives` that names the type, every such call is refused (P0201).
- A type parameter of the trait itself, as in `Into<T>`, is inferred with a
  contract too. One implementation for every pair of types is refused (P0236), and a
  call cannot write that parameter.
- Written targets, `n.transmute<f32>()`, check today with a contract.

The examples were run on the compiler of PR 463 with stand-in declarations of these
methods, which have no contract. The target is found from the function's result, a
binding, an argument, a field and a later use. That compiler still refuses, with
P0300 or P0200, three forms that the build needs:
- a method of a trait called on an array, `packet.transmute()`;
- a trait method that gives a borrow, called through a bound (`T: IntoBytes`);
- a body in the trait itself for a method that gives a borrow.

### 2026-12-24 06:12Z, the owner on T9 and RFC 0003
The draft had proposed an exception in `fn.contract.determined` for types that a
contract names only in proofs. The owner's understanding of RFC 0003 is that an
entry's type is never inferred from the caller's scope, and that a type fixed by
something the user has written somewhere, through inference, is fair game. The
rule was about `needs`, and not about basic generic type parameters.

So the rule's words "and not from an expected type" go, for every parameter and
every entry, permissions included. What was checked:
- Without a contract, today's compiler infers a logical parameter from the
  expected type as well, a lifetime and a `Nat` index. With `needs(&Alive<k>)` the
  same call is refused.
- Of the reject examples of `fn.contract.determined`, one depends on those words,
  `fn-determined/expected-result-does-not-fix`. The build replaces it, since
  tests of the compiler read the file. In the others nothing but the scope
  could fix the parameter, and they stay rejected.
- The words were recorded with the rule on 2026-12-02 (issue
  [fungible-contracts](fungible-contracts.md)). The decision
  `call-never-infers-generics-from-needs` speaks of the scope alone.

### 2026-12-24, a third review, of what changed after the second
12 findings on the correction to RFC 0003, on the methods and on T10 and T11, all
answered in the text. The ones that changed a rule:
- An inferred lifetime could have been one that a `using` block opens after the
  call. What is inferred now names only what is in scope at the call.
- Sentences of `fn.contract.determined` and `fn.contract.find` that were left as they
  stood still refused the new accept examples. The first rule is now given
  whole.
- A default is taken when it is for a function without a contract, so an expected
  type comes before it. Today a parameter in a contract takes its default at
  once.
- `gen.derive.shape.no-mut` says that no trait with a `&mut self` method is
  derived. The text now says that it is about shapes, which these derives don't
  use.

The build needs one more form that the compiler of PR 463 refuses (P0300): a required
method of a trait with a bound on `Self`, as `view_mut` has.

### 2026-12-24, main moved on
RFC 0120 removes `rewrite`, so the three accept examples that had one are written
without it (`transmute/two-bools-by-hand`, `transmute/view-slice` and the package
`transmute/enum-value`). Nothing of RFC 0111 is built, so their new proofs were
tried with stand-ins: the strategies on main's compiler at 72ff69a1c, and the steps
that compute a size on the compiler of PR 463. No rule or choice changes.

### 2026-12-26, `foundation` and `align(..)` are on main
Every rule that RFC 0111 amends still has the text it quotes. One thing for the
build: `array_part` and `transmute/two-bools-by-hand` index the snapshot of an array,
`s[0]` with `s: Snap<[u8; 2]>`, for the snapshot of an element. Main's type checker
gives that the type `<Snap<[u8; 2]> as Index<usize>>::Output` and refuses it as a
`Snap<u8>` (P0200).

### 2026-12-26 08:44Z, the owner asked for an audit

84 crates were scanned, about 9,500 conversions. Of these, 310 `transmute`-like
calls and a sample of 260 pointer casts were read. Values and views of one size
are covered. Not covered, and put to the owner one at a time: larger elements and
prefixes (T12), a wrapper around a borrow (T13), arrays of any `T` regrouped, and
the size of a generic struct whose fields have one type. `as_array` in std is
`checked-array-loans.md`'s. Two smaller findings: the derive should give the law
"the fields are valid, so the struct is", and proof search doesn't read
`n * layout_size<u8>()` as `n`.

### 2026-12-26 08:58Z, the owner on T12

"Yes, slices and prefixes", on a card whose option said that `&[u8]` can be read
as `&[u32]`, or as a header plus the rest, with a proof or a run-time test of
length and address. The rules aren't written yet; they follow once the audit's
other choices are settled.

### 2026-12-26 08:59Z, the owner on T13

"Yes, where the field is visible", on a card whose option said that `wrap` and
`wrap_mut` work wherever `Meters { value: t }` would, with no derive, and that an
author who wants to offer it to other modules writes a public function. The message
beside it added that a wrapper with a proof field asks for that proof.

### 2026-12-26 09:01Z, the owner on the audit

"Can you please take an edit pass on the RFC and make it cover all identified cases. Note
that our goal with Proverb is that there are no legitimate use cases left which can't be
covered via proofs without unsafe (since there is no unsafe in the language). Also zero
copy conversions from crates like bytemuck are worth supporting as well - please include
them in your analysis and edits to the rfc".

So T14 is taken as answered, and T15 to T22 are written into the draft as recommended. The
functions of `bytemuck` 1.25 and `zerocopy` 0.8 were listed and compared: the RFC's section
"What it covers" has both tables, with what is still missing. Those are atomic access to a
borrowed place (std's, over RFC 0134), a struct that holds an owner and a borrow of it, and
an allocator that hands out zeroed memory.

A fresh review of the new rules (2026-12-26) had 18 findings, and all are answered in the text.
Six were about soundness: slices of elements without bytes, `align_to` for such a type, the
payload of an enum inside a union, a wrapper with a permission, races between two halves of a
view, and `recast` of part of a run. `view_mut` now takes a type of which only some bytes are a
value, with a proof, and `Zeroable` became a class of its own.

### 2026-12-26 22:01Z, fewer names

The owner: "Can we keep a smaller set of names while still supporting the entire menu of options?" The
answer was one set of verbs for both kinds of conversion, about 11 functions. The owner then
asked "Would it make sense to have coerce as separate method? Or would it add lots of methods
again?" (22:05Z), and said yes to the list with `coerce`, `coerce_ref` and `coerce_mut` (22:08Z). In
writing the rules `Vec` got a method of its own, `coerce_inner`, so that the language knows no library
type.

A second fresh review found 15 points, three of them holes in the first rules for `coerce`: its evidence
was a value whose conditions could differ for the same two types, and an empty `Vec` could change the
size of its elements. `coerce` now rests on four propositions that depend on the two types alone.
A third review of those four found 10 more points, all about their edges: arrays with no elements,
regrouped arrays of a type with a proof, and the contracts of `coerce_inner`. All are fixed.
A fourth, by a new reviewer, found 10 points: two laws read in both directions proved something false
about empty arrays, and a type inside two newtypes lost its proof. The parts of a type are defined more
simply now, and each column of the table says in which direction it holds.

An architecture review on the pull request, 2026-12-26, led to four changes: `try_transmute` is ordinary
code over one run-time test, `check`, that the derive writes; `try_view` is a trusted rule of
lifetimes with its own entry; the build has to prove reads of padded types and writes through parts of
a view, which today's Lean file leaves out; and `Encode`, `Decode` and `convert` stay for values that
have more than bytes.

A second architecture review, 2026-12-26, found that a field without bytes was not asked to be valid,
so a nested struct with a proof that never holds could be made from bytes. Every field counts now, and
a derive proves that bytes are valid exactly if a value is read from them. The length of a slice is
bounded in `fits` for the same reason. That the alignment is compared between types is now called a
choice of scope, since RFC 0121 lets a proof speak of a slice's address.

The owner accepted RFC 0111 on 2026-12-27, 00:36 UTC
([decision](../design/decisions/rfc-0111-accepted.md)).
