# Trait values

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0012; the parser, Lean model and compiler work for trait values
- **Rules:** `gen.no-dyn`, `core.syntax.none`, `gen.any.type`, `gen.any.layout`, `gen.any.construct`, `gen.any.prebuilt`, `gen.any.keys`, `gen.any.destructure`, `gen.any.scope`, `gen.any.model`, `gen.any.held`, `gen.any.compile`

## Question

Should Proverb have trait values as [RFC 0012](../design/rfcs/0012-trait-values.md)
proposes, and how should the choices it leaves open be settled?

## Decisions

1. **Accept RFC 0012**, as rewritten to the owner's decisions of 2026-12-06:
   - trait value types `Any<|S: B| Body>`, with a body whose runtime layout does not depend on the hidden types (`LayoutIndependent`, decision 10);
   - a constructor that is the type itself, as for a tuple struct;
   - an irrefutable destructuring pattern in `let` and `match` (3h);
   - opaque snapshots and models, and a `Held` that is itself a logical trait value (decision 13);
   - keys of hidden types visible in the trait value type (`gen.any.keys`);
   - durable dictionaries (decision 2);
   - no implementation of the bound and no method shorthand;
   - dictionary compilation of code reached from a destructure, in every profile.

   **Decided by the owner, 2026-12-07: accepted.** Items 4, 8 and 9, tuple structs and frame-local dictionaries stay separate work; acceptance does not settle them.

2. **Durable dictionaries.** A trait value keeps its dictionary addresses
   after the code that packed it returns. A dictionary for an
   implementation resolved at compilation is a constant. These are not:
   - one built at run time from other dictionaries, such as an instance
     `Pair<T>: Show` for a `T` from an unpack;
   - an instance in a development build's generic code;
   - an instance in a packed `move` closure that captures values of an
     unpacked type.

   Repacking in a loop (`d = twin(d)` with `Pair<X>: Show`) makes a new
   instance on every pass, the type growth that `gen.recursion` rejects
   statically.

   Options:
   - (a) A runtime cache of instantiated dictionaries, built once and
     never freed, as Swift's runtime does. It needs a trust entry and,
     once there are threads, synchronization inside the runtime. Its
     memory is unbounded under type growth.
   - (b) Construction only from implementations resolved at compilation.
     Generic signatures whose bodies construct a trait value from a type
     that mentions a parameter carry a marker, so that a caller passing a
     destructured type can be rejected. It
     keeps all dictionaries constant, but it makes `wrap<C: Show>` need the
     marker and puts a body property in signatures.
   - (c) A dictionary built at run time is copied into the trait value's
     own allocation. Constructing such a type then needs an owning body and
     an allocator. Memory is freed with the value, at the cost of a larger
     allocation and a per-value copy.

   **Decided by the owner, 2026-12-06: option (b).** The hidden type of a new `Any` must be one of:
   - fully known at compile time, so its dictionaries are constants;
   - exactly a type introduced by destructuring an `Any`, whose dictionaries already exist.

   A compound type around a hidden type, such as `Pair<T>` or a `move` closure capturing a value of type `T`, is rejected.

   In generic code, durability is stated by a class on type parameters (decision 12), so a dictionary passed into generic code is never a temporary. Decorating the trait value itself (`Logging { inner: AnyHandler }`) remains possible, at the cost of one more dispatch. Option (c) may be added later for owning bodies without breaking programs accepted under (b).

   The open cases follow from this. The generic wrapper is accepted when its parameter is `Prebuilt` and rejected otherwise, and the `Pair<T>` case is rejected.

3. **Spelling of the type.** Every option below is open. In conversation the owner said he likes the closure form (3d) best, with E4 (3c) next.
   - (3a) `Box<dyn Show>`: `dyn Bound` only as the pointee of a holder type.
   - (3b) `Box<any Show>`: the same with another keyword.
   - (3c) `Dyn<Bound, Body>` with a hole marking the hidden type. The hole is one of:
     - E1 `Box<_>`
     - E2 a contextual word (`Box<it>`)
     - E3 `Box<?>`
     - E4 a binder in the argument list (`Dyn<S: Show, Box<S>>`)
     - E5 the trait in hole position (`Dyn<Box<Show>>`)
     - `Self` as the hole
   - (3d) The closure form `Dyn<|S: Show| Box<S>>`. The argument is a function from types to types. The binder may also bind opaque logical parameters (`|a: AllocId|`) and possibly several names. It mirrors the closure form of unpacking (decision 3f).
   - (3e) A declared type with a hidden parameter, `dyn struct AnyShow<dyn S: Show> { .. }`. Under 3d this is not needed: `struct AnyShow(Dyn<|S: Show| Box<S>>)` is a nominal newtype, and `type` gives an alias.
   - (3f) Unpacking as a closure generic in a type, `d.unpack(|T, b: &Box<T>| ..)`, against the `using` form. The closure form needs closures generic in a type, which extends the existing closures generic in a logical value. The `using` form keeps `return`, `break` and `?`, and lets facts survive. To be explored by the owner.
   - (3g) The name of the type former. The owner prefers `Any` for this one and `Some` for the static form (decision 9), over `Dyn` and `Impl`: the names should say what the type means. Hiding static or dynamic dispatch is acceptable, as many types hide whether they live on the stack or the heap. Whether `Some` can be told apart from `Option::Some` cleanly, or which other pair to use, is open.

   **Chosen by the owner, 2026-12-06:** the type is written `Any<|S: B| Body>` (3d with the name from 3g). The static form is `Some<|S: B| Body>`, and `One` is the fallback if the overlap with `Option::Some` proves confusing in practice. `Any` and `Some` are prelude names, kept apart from the `Some` variant by namespace (see 3h). The spelling of unpacking (3f) and the rest of the surface syntax are still open. The RFC has since been rewritten to this spelling.

3h. **Unpacking and constructing (the owner's direction).** An `Any` is conceptually a tuple struct with one field, `Any<|S: B| Body>(Body)`, so it has no `pack` or `unpack` operation in source. Tuple structs are to be added ([tuple-structs](tuple-structs.md)).
   - **Construction** uses the type as constructor: `AnyShow(Box::new(p))`, or bare `Any(..)` with an expected type. An alias of an `Any` type may be used as its constructor and pattern.
   - **Unpacking** uses the pattern, in `let` or `match`. The mode is marked on the scrutinee:
     - `let AnyShow(b) = &d;`
     - `let Any::<T>(b) = &mut d;` (named)
     - `let AnyShow(x) = d;` (by value)

     `T` is optional and always newly bound. A name already in scope as a type is an error. Under `&` or `&mut`, the pattern binds aliases with the existing alias rules. Exits and facts work as in any block; facts that mention `T` end with its scope.
   - **There is exactly one constructor**, so the pattern is irrefutable and `let` works. Sums with existential cases are enums with `Any` payloads, and patterns nest.
   - **Testing the hidden type** uses `T::same::<U>()`, which returns `(r: bool)` with `gives(@(r <==> T == U))`. The fact reaches the branch by `logic.facts.flow`. `rewrite T => U;` then applies it, and `let h: @(T == U) = _;` names it. Structural and existential questions (whether it is a `Vec` of something, or a `Ref` with some lifetime) return an `Any` over proofs, which is taken apart by the same pattern.
   - **Match guards** (`Any::<T>(b) if T::same::<Point>() => ..`) are a separate general feature.
   - **Alternatives considered:**
     - the closure form `unpack!(mode d, |T, b| ..)`, with literal closures treated as inline;
     - `using` scopes;
     - type-test patterns such as `is Point` and `T == Point`, which the owner disliked;
     - `pack` as an associated function;
     - `pack!` and `unpack!` as built-in forms or keywords.
   - **No method shorthand** (decided by the owner). A method of the bound is called after destructuring. Where a user wants direct calls, they write a newtype (a tuple struct around the `Any`) with a forwarding implementation, which is ordinary Proverb. `Deref` cannot express a shorthand, because its `Target` would be the hidden type. Implicit opening (a built-in `d.m(..)` rule) and forwarding implementations on `Any` types themselves were considered, and either can be added later without breaking programs.
   - **`Any` is a prelude name, not a keyword.** In the type namespace it is a compiler-provided type former whose one argument has the form `|binders| Type`. In the value namespace it is the tuple-struct constructor. `Some` exists only in the type namespace and has no constructor, so it never clashes with `Option::Some`. Both may be shadowed like any prelude name.

4. **Inline storage.** Whether the body may also be an inline buffer,
   `Inline<N, S>`, with a proof at construction that the hidden type fits on
   the target. It saves an allocation per element. Recommendation: later, in
   its own RFC. Blocks nothing.

5. **Model.** Opaque as proposed. The alternative is transparent: a
   dependent pair of a model type and a value. That lets the logic look
   inside a trait value, but raises the universe of every model that
   contains one. Recommendation: opaque. Blocks nothing now.

6. **Forwarding implementations.** Whether a program may write
   `impl Show for Any<|S: Show| Box<S>>` by destructuring, which needs
   orphan rules for trait value types. Superseded for now by 3h: a newtype
   with a forwarding implementation needs no new rule. Recommendation: not
   in RFC 0012. Blocks nothing.

7. **Dictionary per trait.** One dictionary address per trait of the
   bound, as proposed, or one combined dictionary. Per trait costs a word
   for each extra trait. It means an upcast never builds a dictionary.
   Recommendation: per trait. Blocks the erasure work.

8. **Downcasting.** Proof-returning downcasting, in two parts, each its own RFC after this one.
   - (8a) **Type-equality propositions:** `@(T == U)` over runtime types, and a zero-cost cast of a place, value, permission or proof along one. This is independent of trait values. Proof fields in enums then give GADTs (`enum Expr<T> { Int(i64, @(T == i64)), .. }`).
   - (8b) **`Typed` and `same`.** `Typed` is a compiler-derived trait with one blanket implementation. `T::same::<U>() -> Option<@(T == U)>` compares runtime type identities and is the one trusted primitive. It is opt-in through the bound, which keeps generic code that does not ask for it parametric.

   What the proofs give over a narrow `downcast`:
   - conversion of everything that mentions `T`, such as a whole `Vec<T>` column, permissions and proofs;
   - sound explicit specialization, folded away in release builds;
   - facts kept across the test;
   - a check made once and its proof reused;
   - type maps without trusted code.

   It needs at run time:
   - one identity word per dictionary, never per value;
   - identities that are truly unique: the address of a symbol deduplicated by the linker (one per type instance), or a structural descriptor. A hash is not enough, because a collision would give a false proof;
   - canonical identities for instances built at run time, tied to decision 2.

   Logical parameters are erased, so `same::<U>` first accepts only types `U` without logical parameters. A later form may bind the erased parameters existentially: `Option<Any<|k: Lifetime| @(T == Ref<k, u32>)>>`.

   The owner chose proofs over a narrow downcast. Blocks nothing in RFC 0012.

9. **A static counterpart.** A hidden type known to the compiler, one per declaration, with no dictionary. It covers results such as `fn counter(n: u32) -> Some<|S: Iterator<Item = u32>| S>` and makes it possible to return `move` closures (a deferred item). It uses the same binder notation and needs no `Indirect`. Its name pairs with 3g: `Any`/`Some` as in Swift (but `Some` is also `Option`'s constructor), or `Dyn` with `Impl` or `Opaque`. Recommendation: a separate RFC; choose 3d and 3g with it in mind.

10. **Layout requirement.** The body must have a layout independent of `S`, not merely put `S` behind a fixed list of pointer types. Uniformity is defined by structure:
    - erased fields never matter;
    - `Ptr<X>` is always uniform;
    - tuples and arrays are uniform when their components are;
    - a struct or enum is uniform when the declaration of each type it applies to `S` declares itself indirect in that parameter.

    Indirectness is declared and checked against the declaration's own fields, not inferred, so it is a public commitment. The standard holder types and `Vec`/`VecIn` declare it, and users may declare their own holders. `Dyn<|S: Column| Vec<S>>` is then one contiguous column of a hidden element type, dispatched once per column. Sub-questions, each with the owner's stated preference or the agent's recommendation:
    - the marker's spelling: `#[derive(Indirect(T))]`, a parameter keyword, or an attribute. Recommendation: `derive`;
    - whether `Vec` and `VecIn` declare it. Recommendation: yes;
    - whether a type whose parameter appears only in erased fields may declare it. Recommendation: yes.

    **Decided by the owner, 2026-12-06:**
    - The marker uses `derive`. A future `#[mark(..)]` attribute may take this role if Proverb adds one.
    - `Vec` and `VecIn` declare it.
    - A type whose parameter appears only in erased fields may declare it.

    The owner chose the name `LayoutIndependent(T)`. It is rarely written but read in diagnostics, so a name that explains itself was preferred over `Indirect`, `NonDirect` or `Uniform`.

    Blocks: nothing further; `gen.any.layout` and `gen.any.layout.marker` state it.

11. **Several binders.** The rewritten RFC allows more than one binder, including opaque logical ones (`Any<|S: Show, a: AllocId| BoxIn<a, S>>`). The pattern names them in order. **Decided by the owner, 2026-12-06: keep them.**

12. **The `Prebuilt` class** (named `Durable` in the first rewrite). Decision 2 rejects compound types around a hidden type, and that must also hold in generic code. **Decided by the owner, 2026-12-06:**
    - `Prebuilt` is a class for *closed* types. A type has it when it mentions no destructured type, no `using` key, and no type parameter that lacks it, like Rust's `T: 'static` extended to hidden types.
    - A bound requests it, and it is checked where a declaration is instantiated.
    - A witness is either exactly a destructured type (re-wrapping and upcasting), or a type that mentions no destructured type and no type parameter except `Prebuilt` ones.
    - Generic functions that build a trait value from a witness that mentions a parameter are specialized in every profile.

    This closes two holes a reviewer found:
    - `Pair<C>` inside a generic helper, when `C` is secretly a destructured `T`;
    - a caller's `using` key hidden through a generic wrapper.

    `Static` was left unclaimed. The rule is `gen.any.prebuilt`.

13. **`Held` and `abandon`.** What is the `Held` of a trait value, so that an arena can release trait values by its erased walk (`mem.containers.release`)? The Lean spike ([spikes/any-lean](../spikes/any-lean/README.md), `Held.lean`) checked three rules. All three are sound: an accepted release never gets stuck and returns exactly the value's blocks.
    - **(a) Opaque**, the current text of `gen.any.model`. The trait value's `Held` cannot be taken apart. This rejects even `Any<|S: Show| BoxIn<a, S>>`: the box's block is linear, so the `Held` is linear whatever `S` is. Yet every runtime value of that type releases cleanly. An arena holding trait values could never be destroyed.
    - **(b) Through the dictionary when the bound includes `Dissolve<a>`.** This is what the issue first leaned to. It accepts `Any<|S: Job + ?Discard + Dissolve<a>| BoxIn<a, S>>`, but still rejects the `Show` case above. It accepts nothing that (c) rejects.
    - **(c) Transparent.** `Held<Any<|S: B| Body>>` is the logical trait value `Any<|S: B| Held<Body>>`. Erased code takes it apart as a destructure, with a fresh `S` and the scope rules. The walk drops `Held<S>` when `S` is `Discard`, and dissolves it through the bound when the bound includes `Dissolve<a>`. Otherwise it rejects, which is required: `Any<|S: Job + ?Discard| BoxIn<a, S>>` has values that cannot be released.

    **Decided by the owner, 2026-12-07: (c).** The rule is `gen.any.held`. It came with these changes:
    - `gen.any.model` keeps snapshots and models opaque, and only `Held` becomes transparent.
    - A construction gives the fact `held(Any(e)) = Any(held(e))`.
    - `gen.any.destructure.fresh` says "not known to equal" instead of "distinct from". With that fact, a provable `S ≠ C` would be inconsistent. The runtime soundness proof (`Exist.lean`) already treats a destructured type as unknown, not as unequal.

    Still open:
    - The arena's static count (`outstanding === count(list)`) needs the count of a trait value. Under (c) it is computed from `Held`, but nothing in the model checks how user code states it.
    - Logical binders are not modelled.
    - Blocks: nothing in the surface rules.

14. **How trait values are compiled.** The accepted text gave a trait value one dictionary address per trait, and compiled destructured code once with dictionaries in every profile. The existing development compiler never uses runtime-sized storage, and a destructure block has no per-instance adapter. Options: (A) full dictionaries with runtime-sized slots in erasure and all three backends; (B) dictionaries, but reject destructured code that needs the hidden type's layout; (C) specialize each destructure for every witness list, which is finite.
    **Decided by the owner, 2026-12-07: C now, A later.** `gen.any.compile` is revised to make the representation implementation-defined and to specialize per witness. A is recorded in [trait-value-dictionaries](trait-value-dictionaries.md).

## Log

### 2026-12-06, RFC 0012 design PR
- In conversation, the owner asked whether Proverb should have something
  like Rust's `dyn`, and with what costs. Several designs were compared.
- The owner chose the sized existential with an explicit unpack over an
  automatic implementation of the bound by the trait value.
- He asked to call the operation `unpack`, to go with `pack`, and suggested
  tying it to `using`, as `x.unpack<S>()`.
- He asked for an RFC to be written and discussed afterwards.
- Writing it found decision 2. Nothing beyond the direction of decision 1
  is decided.

### 2026-12-06, adversarial review of PR #104
A fresh review agent reported twenty findings. The proposal was revised:
- It defines the snapshot and `Held` of a trait value.
- It lists revisions of `ops.using`, `core.syntax.none` and
  `builtin.syntax`.
- It keeps keys of hidden types in scope.
- It states the escape rule as a scoping rule, covering closures, member
  terms and linear values.
- It says which facts survive a block.
- It requires `Discard` at `pack!`.
- It rejects function addresses at unpacked types.
- It makes the layout rule an explicit list.
- It uses `pack!` instead of a keyword.
- It corrects several examples.

Decision 2 gained type growth and closures, and lost its recommendation.
Decisions 6 and 7 were added.

### 2026-12-06, conversation after the review
- The owner found `dyn<S: Show> Box<S>` inconsistent with the rest of the syntax and asked for options; they are under decision 3.
- He likes the closure form `Dyn<|S: Show| Box<S>>` best, with E4 next. He asked that every option be kept open.
- He liked the closure form of unpacking and will explore it.
- He asked for the body requirement to be made precise and open to user-defined holders (decision 10).
- A comparison with Scala showed that `gen.dyn.pack.keys`, as revised after the review, tracked keys on values rather than in types. A key could then leave its block through a function signature. The owner approved the fix: a key or unpacked type the hidden type mentions must be mentioned by the trait value type.
- He approved recording a static counterpart (decision 9) and proof-returning downcasting (decision 8) as later work. He asked whether `Any` should be the name.

### 2026-12-06, later
- The owner chose proof-returning downcasting (decision 8, now in two parts).
- He prefers `Any` and `Some` as names (3g).
- He asked whether the binder notation extends to other quantifiers, such as for-all and exists.
- The owner settled the type spelling as `Any<|S: B| Body>`, with `Some<|S: B| Body>` for the static form and `One` as the fallback (3g). He chose `Some` over `One` for Swift's `any`/`some` precedent.
- He asked to revisit the rest of the surface syntax for ergonomics.
- Later, the owner favoured the closure form of unpacking as the only form, with the mode marked on the trait value (`unpack!(&mut d, |T, b| ..)`).
- He decided against a special rule for closures inside `pack!`; a helper with a bounded type parameter is used instead.
- He decided against an explicit hidden type `pack!::<C>`.
- He decided against an `unpack!` over several trait values at once.
- The method shorthand `d.m()` is still being considered, framed as a question of `Deref`.
- He asked whether `pack` and `unpack` could be methods on `Any` and `Some` instead of built-in forms.
- After exploring several forms, the owner settled on unpacking by pattern, as a tuple struct, with no `pack` operation (3h). Tuple structs are to be added generally ([tuple-structs](tuple-structs.md)). Type tests go through `same` and facts, not through type-test patterns.
- The owner decided against a method shorthand: users destructure, or write a newtype with a forwarding implementation (3h). He agreed that `Any` is a prelude name rather than a keyword.
- The owner chose option (b) for durable dictionaries: compound types around a hidden type are rejected, and development builds specialize functions that construct an `Any`. The language can widen this later.
- The owner decided the `Indirect` details: the marker uses `derive`, `Vec` and `VecIn` declare it, and erased-only holders are allowed. He noted that a `#[mark(..)]` attribute could be useful later. The marker's name is still open.
- The owner chose the name `LayoutIndependent` for the layout marker.

### 2026-12-06, RFC 0012 rewrite
- The RFC, its proposed chapter and its package cases were rewritten to the decided design. Rule identifiers changed from `gen.dyn.*` to `gen.any.*`, and the drafts' revisions of `ops.using` and `builtin.syntax` were withdrawn.
- Writing it found that decision 2 also needs a way to state durability in generic signatures. That is decision 12.
- Decision 11 records that the RFC allows several binders.
- The owner decided to keep several binders (decision 11). He asked who would write, read and use `Durable` (decision 12).
- The owner named the class `Prebuilt` (decision 12), leaving `Static` free for later uses. He mentioned that the macro and compile-time design currently uses `Literal` for types that may be const parameters.

### 2026-12-06, review of the rewrite
Two reviewers read the rewrite.
- **Applied:**
  - The key rule now distinguishes the witness being hidden from its dependencies. The direct upcast is accepted, and a key the hidden value may carry stays visible.
  - Logical witnesses are covered by the construct and scope rules, with a case that hides an allocator identity.
  - Facts after an exclusive destructure are stated, as after any write.
  - The dictionary layout is implementation-defined.
  - Interoperability notes were added.
  - Stale text in this issue was corrected.
  - The reviewers' acceptance cases were added: a direct upcast is accepted; a generic wrapper hiding a key and a generic helper wrapping a destructured type in `Pair` are both rejected.
- **Decided by the owner:** `Prebuilt` is a class for closed types (decision 12). The frame-local exemption is recorded as a later extension in [frame-local-dictionaries](frame-local-dictionaries.md).
- **Recorded as open:** `Held` and `abandon` (decision 13).

### 2026-12-07, Lean spike
- The owner asked for a standalone Lean model in the PR, kept out of `lean/`. It is in [spikes/any-lean](../spikes/any-lean/README.md). It checks soundness of construction and destructuring, `gen.any.prebuilt` under instantiation, `gen.any.keys`, and `gen.any.layout`. The earlier rules that the reviews broke are each refuted there by a counterexample. It found no new problem with the current rules.
- The owner asked to test decision 13 with the model. The result is recorded under decision 13. The opaque `Held` rejects even trait values whose bound is `Discard`, as soon as the body holds an arena block. The dictionary rule covers only bounds that name `Dissolve`. The transparent rule covers both, and rejects only what must be rejected. It is recommended, with a narrower wording of freshness. Not decided.
- The owner chose (c) for decision 13, as the only rule that releases both cases. `gen.any.held` was added; `gen.any.model` and `gen.any.destructure.fresh` were revised; three package cases were added.

### 2026-12-07, acceptance
- The owner accepted RFC 0012 (decision 1) and asked for implementation to start in a build PR. The RFC is marked `accepted`, chapter 23 loses its proposed marker, and the revisions of `gen.no-dyn` and `core.syntax.none` are applied. The task is [trait-values-impl](trait-values-impl.md).

### 2026-12-07, compilation
- While building, the dictionary representation turned out to need runtime-sized stack slots, which the development compiler does not have. The owner chose specialization per witness now, with dictionaries later (decision 14). `gen.any.compile` and the RFC's compilation section are revised; the planned work is [trait-value-dictionaries](trait-value-dictionaries.md).
