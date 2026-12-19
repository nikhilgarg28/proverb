# Rust interop

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0016; the bridge generator and its manifest section
- **Rules:** none yet

## Question

Should Proverb use Rust crates through a generated shim and a typed wire, as
[RFC 0016](../design/rfcs/0016-rust-interop.md) proposes, and how should the
choices below be settled? The Lean model in `spikes/rust-interop/lean/`
states each choice as a switch, so the cost of each is measurable on the
survey of the top 100 crates.

## Decisions

1. **Direction.** Separate type universes, a generated shim crate per
   binary, and a wire of C ABI shapes. Recommendation: accept.

2. **Lifetimes (switch L).** Rust lifetimes become Proverb lifetime
   parameters; borrows are `Ref<k, T>`; a Rust value that borrows is a
   linear handle naming its keys. The rules the generator applies:
   - a lifetime used once, as a parameter's outer reference, is a
     call-scoped mode;
   - `'static`, and a lifetime only the result mentions, is the caller's
     choice;
   - lifetimes related by an outlives bound share one key.

   Removing L loses 7,966 of 26,995 functions. Recommendation: accept.
   Later, outlives evidence in the lifetime library could replace merging.

3. **Generic instances (switch G).** One shim function per instance the
   program uses. `ToRust` and `FromRust` must be derived traits with one
   blanket implementation, because RFC 0012 lets no other implementation
   name a trait value type. Removing G loses 3,801 functions.
   Recommendation: accept.

4. **Rust generics needing a static member of a hidden type.** Inside a
   destructure of a trait value, and in development builds, Proverb code is
   compiled with dictionaries. A bridged Rust generic that needs a static
   member of its type argument (`T::default()`, `T::deserialize`) then has
   no Rust instance to call. Options:
   - (a) refuse such calls;
   - (b) a whole-program `ToRust` dictionary that points to each type's Rust
     instances. RFC 0012's durability rule makes every hidden type known at
     compile time, so this is possible.

   Recommendation: (a) first, (b) when a program needs it.

5. **Trait values (switch D, RFC 0012).** Proverb objects reach Rust as
   trait values; generic methods go through dictionaries. Needs from RFC
   0012:
   - a dictionary layout the shim can read;
   - admission of trait values to `extern` signatures.

   Suggested to RFC 0012: a trait value whose type mentions a key from a
   `using` block in the current function cannot outlive the function, so it
   could skip `Durable`. Without that, `Durable` spreads through generic code
   that passes values to bridged generic methods. Recommendation: accept D.

6. **`unsafe fn` and raw pointers.** An `unsafe fn` crosses only with a
   contract, a trusted declaration in the trust report. A raw pointer out of
   Rust is `Option<Ptr<T>>`; into Rust it needs a contract. Open: the
   contract format, and whether agents may draft contracts from "# Safety"
   sections for human review. Recommendation: refuse by default, contracts
   opt in.

7. **Copies at the boundary (switch N9).** `&[T]` of a type without Rust's
   layout is converted element by element (handles cloned, `&mut` copied
   back). It loses address identity. Exact layouts make most slices views.
   Options: on by default, or opt in per item. Recommendation: opt in per
   item in the notes, since it is the only rule that changes Rust's
   semantics.

8. **`'static` arguments (switch S).** `Ref<Static, T>` from a Proverb
   static, or from a value explicitly leaked into Rust. Needs one library
   rule. Recommendation: accept.

9. **Closures (switch N7).** A Proverb closure crosses as a trait value.
   Depends on RFC 0012 and function-pointer values. Recommendation: accept
   with D.

10. **`f16` and `f128` (switch F).** By default they cross as their bits
    (`u16`, `u128`). With F, Proverb gains IEEE binary16 and binary128.
    Recommendation: bits now; the types in their own RFC if wanted.

11. **Smaller switches.** `!` as a declared result (N2); `&mut str` crossing
    like `&mut [u8]` (N10); target-width `str` and slice lengths (W, PR
    #101, already agreed). Recommendation: accept all three.

12. **Macros.** Derives on Proverb types run in Rust, on a generated Rust
    twin of the type. Expression macros (`vec!`, `format!`, `json!`) are
    rewritten as Proverb macros. Macros that rewrite Rust code are out.
    Recommendation: twins in the generator; native macros case by case.

13. **Effects.** A Rust function may allocate, panic (which aborts) or do
    I/O, none of which its signature shows. Options:
    - every bridged function needs the program's ambient capabilities;
    - the notes declare a function's effects, with a conservative default.

    Recommendation: the second, defaulting to `Panic` plus I/O.

14. **Thread safety.** `Send`/`Sync` are not tracked. Until Proverb has
    threads, a Rust API that requires `Send` of a Proverb value is refused.
    Recommendation: refuse; revisit with the threading design.

## Log

### 2026-12-07, RFC 0016 draft
- The owner asked for interop with Rust crates (and later other
  languages), explored through code rather than an RFC at first; a spike
  and a Lean model followed.
- In conversation the owner proposed `U128`/`I128` halves on the wire, the
  lifetime library for borrows, and `ToRust` for generics; all three are in
  the model. Since then RFC 0009 gave Proverb `u128`/`i128`, so only the
  wire keeps halves.
- The owner confirmed that `str` and slice lengths should be `usize`
  (PR #101).
- The owner's acceptance bar for bridge rules: sound, deterministic, and no
  new language capability unless an RFC provides it.
- The owner asked for the model to compute exact layouts, so that `&[T]` is
  a view for any `T` with Rust's layout, and for `f16`/`f128` on the wire.
- The owner asked for the PR to carry the model and the RFC with the
  survey's results.
