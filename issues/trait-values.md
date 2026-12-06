# Trait values

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0012; the parser, Lean model and compiler work for trait values
- **Rules:** `gen.no-dyn`, `ops.using`, `core.syntax.none`, `builtin.syntax`, `gen.dyn.type`, `gen.dyn.pack`, `gen.dyn.pack.keys`, `gen.dyn.unpack`, `gen.dyn.model`, `gen.dyn.compile`

## Question

Should Proverb have trait values as [RFC 0012](../design/rfcs/0012-trait-values.md)
proposes, and how should the choices it leaves open be settled?

## Decisions

1. **Accept RFC 0012.** It proposes:
   - trait value types `dyn<S: B> F`, with `S` only as an argument of
     `Ptr`, `Box`, `BoxIn`, `Ref` or `RefMut`;
   - `pack!`;
   - three unpack scopes admitted by a revised `ops.using`;
   - opaque snapshots, models and `Held`;
   - keys of a hidden type kept in scope (`gen.dyn.pack.keys`);
   - no implementation of the bound by the trait value;
   - method calls through `&self` and `&mut self` receivers;
   - dictionary compilation of code under an unpack in every profile.

   Recommendation: accept, after decision 2.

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
   - (b) `pack!` only of implementations resolved at compilation. Generic
     signatures whose bodies pack a type that mentions a parameter carry a
     marker, so that a caller passing an unpacked type can be rejected. It
     keeps all dictionaries constant, but it makes `wrap<C: Show>` need the
     marker and puts a body property in signatures.
   - (c) A dictionary built at run time is copied into the trait value's
     own allocation. `pack!` of such a type then needs an owning `F` and an
     allocator. Memory is freed with the value, at the cost of a larger
     allocation and a per-value copy.

   No recommendation yet: (a) is simplest but trusted and unbounded, (b) is
   the most static but the least modular, and (c) is bounded but
   complicates `pack!`. It blocks the implementation of `gen.dyn.compile`
   and the verdict of
   `litmus-packages/trait-values/pack-generic.open.json`. Example:
   `litmus-packages/trait-values/pack-runtime-dictionary.open.json`.

3. **Spelling.** The proposal writes:
   - `dyn<S: B> F`;
   - `pack!(e)`;
   - `using b = d.unpack<T>();`, with `unpack_mut<T>()` and
     `unpack_owned<T>()`, where `<T>` binds a new name.

   Alternatives:
   - `using <T> b = d.unpack();`, which keeps type argument positions from
     ever binding;
   - other names for the three modes, such as `unpack` / `unpack_mut` /
     `into_unpacked`;
   - a `pack` keyword. Two decided examples declare a function named
     `pack`, so a keyword would change their expectations.

   Recommendation: as proposed, since it follows the owner's suggestion and
   `ops.using`. Blocks: the parser.

4. **Inline storage.** Whether `F` may also be an inline buffer,
   `Inline<N, S>`, with a proof at `pack!` that the hidden type fits on the
   target. It saves an allocation per element. Recommendation: later, in
   its own RFC. Blocks nothing.

5. **Model.** Opaque as proposed. The alternative is transparent: a
   dependent pair of a model type and a value. That lets the logic look
   inside a trait value, but raises the universe of every model that
   contains one. Recommendation: opaque. Blocks nothing now.

6. **Forwarding implementations.** Whether a program may write
   `impl Show for dyn<S: Show> Box<S>` by unpacking, which needs orphan
   rules for trait value types. Recommendation: not in RFC 0012. Blocks
   nothing.

7. **Dictionary per trait.** One dictionary address per trait of the
   bound, as proposed, or one combined dictionary. Per trait costs a word
   for each extra trait. It means an upcast never builds a dictionary.
   Recommendation: per trait. Blocks the erasure work.

8. **Downcasting.** Out of scope for RFC 0012. A downcast giving a proof
   that the hidden type equals a given type would need a type identity in
   the dictionary. Recommendation: leave it out until a use needs it.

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
