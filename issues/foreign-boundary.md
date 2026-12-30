# One boundary for every other language

- **Kind:** decision
- **Status:** closed
- **Closed by:** `design/decisions/rfc-0115-accepted.md`
- **Blocks:** C++ interop in both directions, the revised Rust interop RFC (0048), a Lean provider, and exports that take slices
- **Rules:** `trust.abi.definition`, `trust.abi.values`, `trust.abi.type`, `trust.abi.callback`, `trust.abi.call`, `trust.import.struct`, `trust.import.check`, `trust.import.all-trusted`, `trust.import.roots`, `fn.entry.roots`, `fn.pointer.extern`, `core.check.foreign`, `mod.use.c`, `mod.use.reserved`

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
| I3 | How does Proverb hold an object that foreign code made? | **Decided 2026-12-23:** `Foreign<T>`, one linear type for all of them, and foreign structs that declare logical fields for contracts to speak of ([decision](../design/decisions/one-type-holds-foreign-objects.md)) |
| I4 | How does a slice look in C? | **Decided 2026-12-23:** a pointer and a `size_t` length, as two parameters in that order ([decision](../design/decisions/slices-cross-as-pointer-and-length.md)) |
| I5 | May `Option` and `Result` be the result of a crossing function? | **Decided 2026-12-23:** yes, both, for any type that can cross: a struct of a tag and a union, converted at the call ([decision](../design/decisions/option-and-result-cross-as-results.md)) |
| I6 | What may a callback have? | **Decided 2026-12-23:** a typed context, type parameters when it is not exported by name, and borrowed roots ([decision](../design/decisions/callbacks-have-typed-contexts-and-type-parameters.md)) |
| I7 | Does the evidence behind a promise change what the compiler accepts? | **Decided 2026-12-23:** no, it is only shown in the trust report ([decision](../design/decisions/evidence-for-foreign-promises-is-only-reported.md)) |
| I8 | Where does a package name the library it links? | **Decided 2026-12-23:** in its manifest, `[native.<name>]` ([decision](../design/decisions/native-libraries-are-named-in-the-manifest.md)) |
| I9 | How is a block of foreign declarations written? | **Decided 2026-12-23:** `import c "header.h" { .. }`, the language always named; `use` is for Proverb modules only ([decision](../design/decisions/foreign-blocks-name-their-language.md)) |
| I10 | May two threads use different Proverb objects at the same time? | **Decided 2026-12-23:** yes, except where an object has to stay on one thread. A foreign object has to unless its declaration claims otherwise ([decision](../design/decisions/objects-cross-threads-unless-bound.md)); I12 says how |
| I11 | How does text that ends in a zero byte cross? | **Decided 2026-12-23:** as `&CStr`, a library type, in both directions ([decision](../design/decisions/c-strings-cross-as-cstr.md)). This replaces `[u8]` with a `c_string` proof, which works for imports only |
| I12 | How does code say that something has to stay on its thread? | **Decided 2026-12-23:** with a right, `Current<t>`, that the code which runs there borrows, and with no class of types such as `Send` or `Sync`. A foreign object that is declared without `trusted` is tied to its thread ([decision](../design/decisions/thread-bound-code-borrows-current.md)) |
| I13 | What keeps a loan of a `Current` from reaching another thread through generic code? | **Decided 2026-12-25:** a class `Send` that every type has but `Current` and what holds one, and every type parameter unless it is marked `?Send`; no `Sync` ([decision](../design/decisions/send-is-on-by-default.md)) |
| I14 | May an exported function take a root by value? | **Decided 2026-12-25:** yes, as `main` does, and each call gets a new one. `Current<t>` is still only lent ([decision](../design/decisions/exported-functions-may-take-their-own-roots.md)) |
| I15 | May ordinary code call a function pointer that foreign code hands over? | **Decided 2026-12-26:** yes. The foreign caller promises that the function behaves as its type says, and the trust report lists that promise ([decision](../design/decisions/foreign-function-pointers-are-called-in-ordinary-code.md)) |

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

I3 decided by card (15:55Z): one shared type, `Foreign<T>`, over a wrapper struct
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
suggested. `Foreign<T>` (I3) holds only a struct type that an import declares, since an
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

### 2026-12-23, same thread, threads

I12 was first a question of spelling: how a declaration claims that a type is good for
any thread, with a class `AnyThread` that the compiler works out. The owner withdrew it
(19:04Z): Rust's syntax and meaning would do, but first compare them with the older
studies that separate access from ownership instead of using `Send` and `Sync`
(pull request 39, `design/threading.md`; pull request 260,
`spikes/storage-protocols/atomics.prvb`). The comparison was made on programs for
today's compiler, with ordinary structs in place of the permission.

- What `Sync` says, `&` says already: checked code writes nothing through it.
- What `Send` says about a value is a property of the code that uses the value. A right
  `Here<t>` that the code borrows says it, and leaves the value free to travel.
- A `Here` that could be moved would be handed to another thread. The trial showed two
  ways, by value and with a loan inside a context. A `Here` that is only ever lent, and
  `&mut Here<t>` for every call that hands what it is lent to other threads, close them.

The owner agreed to that design and to a fresh review of it (19:18Z).

That review (one fresh session) reported 18 findings, 4 of them ways to break the rules:
an imported function that returns on another thread; `&mut Globals`, which says nothing
about a callback that a library calls from its own thread; a borrowed result that carries
a loan beyond the call; and an associated type that stands for a `Here`. It also showed
that `&mut Here<t>` was asked of nearly every parallel function and its callers, that a
worker could not post to the loop of another thread, and that a library with a few
functions for any thread had to write everything out. The text answers these: a
function returns on its thread, no root excludes anyone, functions may list the thread
themselves, and one class of types (I13) says what generic code may hand to other
threads. The first version of that class was called `Move` and spoke of moving, because a
`Here` could still be lent with `&mut`.

A second fresh review read only these answers and reported 12 findings. One broke them:
the hidden type of a trait value could be a `Here`. It also showed that nothing needs
`&mut Here<t>`, that accepted programs pass an `Alive<k>` on, and that the class has less
to do if a `Ref` cannot stand for a loan of a `Here`. So a `Here` is only lent with `&`,
and only it lacks the class. The owner asked whether `Move` is not the same as `Send`
(19:54Z). It is, but for which types lack it, so the class is now called `Send`. What is
left is in the RFC's "What does not fit yet".

A third fresh review read the class in this form. It found no checked program that breaks
it, and reported 10 findings on declarations and clarity. Two let a declaration promise a
`Here` that its author never thought of: the compiler added one to each callback, and a
thread could be named in a callback alone. Both are refused now. Closure parameters, the
model of a permission and structs with callbacks got the rules they lacked, and a hidden
type of a trait value needs no mark. These answers were checked by their author only.

### 2026-12-25, project thread "Design concurrency for Proverb"

I13 decided (07:54Z), over `Send` alone as in Rust, without `Here`, and over no class,
with `&mut Here<t>` on each function that starts threads. The design of threads (RFC
0134) builds on `foreign.thread` as this RFC states it.

`Here<t>` is renamed `Current<t>` (08:06Z, same thread). The entries above keep the old
name.

### 2026-12-25, project thread "Design concurrency for Proverb"

I14 asked and decided (22:49Z). An exported function may take its own `Heap`, `Abort`,
`Spawn` or `Globals`. The reason against it was that foreign code can call twice, and the
concurrency design (RFC 0134) lets a program duplicate these roots, so two of one are
normal. With it a foreign caller also promises not to cancel a thread inside a Proverb
function, not to unload the library while its threads run, and to call no Proverb function
in a child that `fork` made. `ThreadLocal<T>` works on foreign threads.

### 2026-12-26, project thread "Design concurrency for Proverb"

A line added to `foreign.frame`, agreed there (00:18Z): an imported function that may
wait borrows `&mut Suspend`, as one that may end the program borrows `&Abort`, and one
that can hold a lock while it waits also borrows `&Deadlock`. RFC 0134 defines both
permissions.

Agreed there as well (01:12Z): a fiber that calls an imported function which may wait
has it run on a helper thread, unless the function borrows a `Current`. That rule is RFC
0134's. `foreign.frame` now says which functions have to borrow one: those that depend on
the thread that calls them.

### 2026-12-26, project thread "Migrate large C++ codebases gradually"

Two changes from building it. An imported function may return a `Box`: `foreign.frame`
says that it gives back one that it was given, but `env.birth` named only `Foreign`. And the
examples name the allocator of each `Box`, since RFC 0139 removed the default one; any
allocator may be used, because only Proverb code frees the box.

I3's type renamed by the owner (06:12Z and 06:25Z): `Own<T>` is too generic a name, and
`Foreign<T>` is the new one. `Adopted<T>` was weighed as well, but `Heap::adopt` already
takes memory over for good, and this object stays foreign.

I15 asked and decided (12:22Z), over the accepted `trust.abi.call`, by which each call
stands in a function marked `trusted`. A foreign caller already promises how the pointers
to memory that it passes behave, and `foreign.caller` says the same of functions, so a
reason at each call would only repeat that promise. An example is a comparator that
LevelDB's C interface takes.

### 2026-12-29, project thread "Migrate large C++ codebases gradually"

A fresh review read what had changed since the RFCs on threads, contracts and waiting were
accepted, and reported 13 findings. The answers that change a rule, for the owner's review:

- A type that lacks `Send` crosses only where the function borrows a `Current`
  (`foreign.thread.send`). `Current` was once the only such type; RFC 0134 added `Rc` and others.
- A function pointer that foreign code hands over, or that an import returns, can be called until
  the program ends (`foreign.caller`, `foreign.frame`).
- An exported function that lists `&mut Suspend` is called on a thread that may wait.
- No `extern fn` pointer type returns a borrow, since no `fn` pointer type does.
- An import whose callback borrows a root after the import has returned lists that root by value.

A second fresh review read these answers and reported 10 findings. The three main answers held for
calls in both directions. Two gaps were left for what an import returns, a function pointer and a
value without `Send`, and `foreign.frame` now covers both. The rest were sentences that disagreed,
and two limits that the RFC now lists: a context without `Send`, and a function pointer that is
only good during the call.

Accepted by the owner (card, 16:28Z), over waiting until the rules on threads are built. The design
and the build land as two pull requests.
