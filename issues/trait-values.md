# Trait values

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0012; the parser, Lean model and compiler work for trait values
- **Rules:** `gen.no-dyn`, `gen.dyn.type`, `gen.dyn.pack`, `gen.dyn.unpack`, `gen.dyn.compile`

## Question

Should Proverb have trait values as [RFC 0012](../design/rfcs/0012-trait-values.md)
proposes, and how should the choices it leaves open be settled?

## Decisions

1. **Accept RFC 0012.** Trait value types `dyn<S: B> F` with `S` only
   behind an address, `pack`, three `using` scopes to unpack, an opaque
   model, no implementation of the bound by the trait value, method calls
   through `&self` and `&mut self` receivers, and dictionary compilation of
   code under an unpack in every profile. Recommendation: accept.

2. **Durable dictionaries.** A trait value keeps its dictionary's address
   after the code that packed it returns. A dictionary for an
   implementation resolved at compilation is a constant; one built at run
   time from other dictionaries (an instance such as `Pair<T, T>: Show` for
   a `T` from an unpack, or generic code in a development build) is not.
   - (a) A runtime cache of instantiated dictionaries, built once and never
     freed, as Swift's runtime does. Needs a trust entry and, once there are
     threads, synchronization inside the runtime.
   - (b) `pack` only of implementations resolved at compilation, with a
     marker on generic signatures whose bodies pack a type that mentions a
     parameter, so callers under an unpack can be rejected.
   - (c) A dictionary built at run time is copied into the trait value's
     own allocation, so `pack` of such a type needs an owning `F` and an
     allocator.
   Recommendation: (a). It keeps the language rules as proposed and puts
   the cost in one small, named trusted component.
   Blocks: implementation of `gen.dyn.compile`. Example:
   `litmus-packages/trait-values/pack-runtime-dictionary.open.json`.

3. **Spelling.** The proposal writes `dyn<S: B> F`, `pack e`, and
   `using b = d.unpack<T>();`, `unpack_mut<T>()`, `unpack_owned<T>()`, where
   `<T>` binds a new name. Alternatives: `using <T> b = d.unpack();`, which
   keeps type argument positions from ever binding; other names for the
   three modes, such as `unpack` / `unpack_mut` / `into_unpacked`; and a
   method-like `e.pack()` in place of the keyword. Recommendation: as
   proposed, since it follows the owner's suggestion and `ops.using`.
   Blocks: the parser.

4. **Inline storage.** Whether `F` may also be an inline buffer,
   `Inline<N, S>`, with a proof at `pack` that the hidden type fits on the
   target. It saves an allocation per element. Recommendation: later, in
   its own RFC. Blocks nothing.

5. **Model.** Opaque as proposed, or transparent (a dependent pair of a
   model type and a value), which lets logic look inside a trait value but
   raises the universe of every model that contains one. Recommendation:
   opaque. Blocks nothing now.

6. **Downcasting.** Out of scope for RFC 0012. A downcast giving a proof
   that the hidden type equals a given type would need a type identity in
   the dictionary. Recommendation: leave out until a use needs it.

## Log

### 2026-12-06, RFC 0012 design PR
In conversation, the owner asked whether Proverb should have something like
Rust's `dyn`, and with what costs. Several designs were compared. The
owner chose the sized existential with an explicit unpack over an
automatic implementation of the bound by the trait value. He asked to call
the operation `unpack`, to go with `pack`, and suggested tying it to
`using`, as `x.unpack<S>()`. He asked for an RFC to be written and
discussed afterwards. Writing it found decision 2; nothing beyond decision
1's direction is decided.
