# Assumptions inside explicitly trusted function bodies

- **Kind:** decision
- **Status:** open
- **Rules:** `mod.std.trusted`, `logic.prove`

A library sometimes needs to implement a runtime operation in Proverb while relying on one logical fact about its result. At present a trusted std declaration has no source body, and each executable declaration needs a validated runtime binding.

The proposed source form keeps the executable body and the rest of its proof obligations checked. For example, a function marked `trusted "platform clock contract"` could write `let h: @ValidReading(r) = assume!(_);` after reading the clock. The explicit form is `assume!(ValidReading(r))`. Each use produces an erased proof of the indicated, well-typed proposition. The proof can then discharge an ordinary obligation. An inferred proposition requires an expected proof type at the expression.

Restrict the expression to its lexically enclosing explicitly trusted function. An ordinary nested function acquires no authority from its parent. Ownership, initialization, permission transfer, call requirements and executable code remain subject to their usual checks. The operation returns a proof; transferring a linear permission still requires its carrier. A false logical assumption can invalidate any proof that depends on it. Each assumption therefore needs a location, proposition and reason in the build trust report, including when reached through a dependency.

The owner proposed the local assumption operation. The open policy question is which packages can introduce such assumptions and how a build authorizes a dependency that contains one. Current approval for bodyless std bindings does not authorize adding an axiom to the kernel for every package. The existing first-class projection rule has a separate implementation task; defining this operation alone cannot supply a subplace, its checked extent or its executable address.

## Log

### 2026-12-05, proposed during the compiler foundations work

Keep this question with the tracked trusted-bodies work. A numbered RFC and explicit trust authorization precede admission of source assumptions in the compiler.
