# One boundary for every other language

- **Kind:** decision
- **Status:** open
- **Blocks:** C++ interop in both directions, the revised Rust interop RFC (0048), a Lean provider, and exports that take slices
- **Rules:** `trust.abi.definition`, `trust.abi.values`, `trust.abi.type`, `trust.abi.callback`, `trust.import.struct`, `trust.import.check`, `trust.import.all-trusted`, `trust.import.roots`, `fn.entry.roots`, `fn.pointer.extern`, `core.check.foreign`, `mod.use.c`, `mod.use.reserved`

## Question

Accept [RFC 0115](../design/rfcs/0115-foreign-boundary.md)? It says what may
pass between Proverb and another language, in both directions, what a foreign
caller promises, and what the trust report lists. C++, Rust and Lean would each
be added on top by an RFC of its own.

## Decisions

| | Question | Recommendation |
|---|---|---|
| I1 | May foreign callers lend memory, objects and rights to an exported function, and does the function need a mark that says so? | **Decided 2026-12-23:** yes, and no mark ([decision](../design/decisions/foreign-code-may-lend-to-extern-fns.md)). The signature shows it, and the trust report and the C header list the promises |
| I2 | May an exported function ask its foreign callers for a proof, such as `i < n`? | No, as decided on 2026-11-30. It tests the condition or returns an error |
| I3 | How does Proverb hold an object that foreign code made? | **Decided 2026-12-23:** `Own<T>`, one linear type for all of them, and foreign structs that declare logical fields for contracts to speak of ([decision](../design/decisions/foreign-objects-held-by-own.md)) |
| I4 | How does a slice look in C? | **Decided 2026-12-23:** a pointer and a `size_t` length, as two parameters in that order ([decision](../design/decisions/slices-cross-as-pointer-and-length.md)) |
| I5 | May `Option` and `Result` be the result of a crossing function? | **Decided 2026-12-23:** yes, both, for any type that can cross: a struct of a tag and a union, converted at the call ([decision](../design/decisions/option-and-result-cross-as-results.md)) |
| I6 | What may a callback have? | **Decided 2026-12-23:** a typed context, type parameters when it is not exported by name, and borrowed roots ([decision](../design/decisions/callbacks-have-typed-contexts-and-type-parameters.md)) |
| I7 | Does the evidence behind a promise change what the compiler accepts? | **Decided 2026-12-23:** no, it is only shown in the trust report ([decision](../design/decisions/evidence-for-foreign-promises-is-only-reported.md)) |
| I8 | Where does a package name the library it links? | **Decided 2026-12-23:** in its manifest, `[native.<name>]` ([decision](../design/decisions/native-libraries-are-named-in-the-manifest.md)) |
| I9 | How is a block of foreign declarations written? | **Decided 2026-12-23:** `import c "header.h" { .. }`, the language always named; `use` is for Proverb modules only ([decision](../design/decisions/foreign-blocks-name-their-language.md)) |
| I10 | May two threads use different Proverb objects at the same time? | **Decided 2026-12-23:** yes, unless the type cannot allow it. The compiler works out which types must stay on one thread, and a foreign type must unless its declaration claims otherwise ([decision](../design/decisions/objects-cross-threads-unless-bound.md)) |
| I11 | How does text that ends in a zero byte cross? | **Decided 2026-12-23:** as `&CStr`, a library type, in both directions ([decision](../design/decisions/c-strings-cross-as-cstr.md)). This replaces `[u8]` with a `c_string` proof, which works for imports only |
| I12 | How does code claim that a type is good for any thread? | `trusted "reason"` with `#[derive(AnyThread)]` on the struct, over a `trusted impl` and over a keyword |

## Log

### 2026-12-23, project thread "Migrate large C++ codebases gradually"

The owner asked for an interop design in which some parts are shared and some
come from the host language, for C, C++, Rust and possibly Lean (11:34Z), and
chose to have the shared core written first, as an RFC (15:10Z). RFC 0115
drafted.

### 2026-12-23, same thread

I1 decided. The owner first chose a written mark on each such function (card,
15:31Z), and then no mark (15:54Z). This changes the entry qualification and the
input rules of [conservative-extern](../design/conservative-extern.md), decided
2026-11-30.

I3 decided by card (15:55Z): one shared type, `Own<T>`, over a wrapper struct
written for each type.

I4 decided by card (15:56Z): two parameters, not one struct.

I9 raised and decided by the owner: "we should rename use to import for foreign
languages while keeping use for native proverb modules" (15:57Z), and "import
should always have language vs special casing c" (15:57Z). The spelling with a
bare word, `import c`, is the RFC's.

I5 decided by card (15:57Z): yes, over admitting only an `extern enum` declared for C.

I6 decided by card (16:27Z): a typed context and generic callbacks, over a typed context alone and over raw pointers. That a callback may borrow roots which the import borrows too was agreed for Rust on 2026-12-10.

I7 decided by card (16:28Z): report only, over a minimum that a package may set and over refusing contracts that nobody tested.

I8 decided by card (16:29Z): the manifest, over the import block and over the command line alone. With I2 unchanged since 2026-11-30, every choice is settled.

A fresh adversarial review read the RFC, its chapter and its examples, and
reported 20 findings. The text and examples answer them. Three answers go beyond
wording, and none changes a choice above: a permission ties foreign objects that
refer to each other (`foreign.frame.kept`), each callback pointer type has one C type
(`foreign.callback.type`), and names in the generated header are fixed
(`foreign.names`).

A second fresh review read the rules changed in answer to the first and reported 12
findings, also answered. Two answers narrow what a choice above might have
suggested. `Own<T>` (I3) holds only a struct type that an import declares, since an
owned number or `char *` would not say which library frees it. And a callback (I6)
cannot use an object connected with one that its caller has in use, because pointer
types list roots only. RFC 0115 is `proposed`.

### 2026-12-23, same thread, evaluation

The owner asked for reviews of the RFC for Rust, C++ and Lean too, for Zig, Python and
JavaScript as an evaluation set, export only, and for trials on real programs in these
languages (17:25Z). Three fresh reviews, one for each of C++, Rust and Lean, and a trial
on seven packages (`spikes/interop-languages`) followed. The RFC's section "What was
tried on real programs" has the results.

I10 decided by card (18:09Z), over one lock for the whole process and over leaving it to
callers. The answer replaces the promise that no two calls which take an object run at
the same time. How a declaration makes the claim is I12.

Changes that follow from the reviews and touch no choice: a library may change its own
objects behind `&` where nobody can see it (`foreign.frame.shared`); a declaration's
borrowed result is tied to its signature (`foreign.borrow.result`); a callback may
borrow a permission that the import borrows, as decided for Rust on 2026-12-10, which
lifts the limit noted above; foreign types may have logical parameters
(`foreign.object`); the report lists what providers generate and what is linked
(`foreign.report`).

I11 decided by card (18:48Z), over `[u8]` with a proof and over raw pointers. It changes
the earlier choice that C strings are `[u8]` with `c_string` as a precondition
(`DECISIONS.md`, `design/strings.md`).

Two more fresh reviews read only what these answers changed, and reported 15 findings and
then 8. All are answered in the text. The answers to the last one were checked by their
author only.
