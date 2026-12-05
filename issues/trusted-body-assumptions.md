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

### 2026-12-05, dependency authorization alternatives

For a build with the dependency path `app → sensors → board_hal`, suppose only `board_hal::read_adc` uses `let h: @(raw < 4096) = assume!(_);`. The function declares a trusted reason that the board configures the ADC for 12-bit readings. Both alternatives check the executable body, erase the proof and report the package, function, reason, proposition and source location.

- Under root package opt-in, the application explicitly allows `board_hal` to introduce assumptions. Calling a trusted dependency does not itself make `sensors` an assumption author. If `sensors` later adds an assumption of its own, a new approval is required. An added assumption within an approved package appears in the report under that package's existing approval.
- Under declaration-based authorization, the dependency author's explicit trusted annotation authorizes the assumption. Adding an assumption in either package changes the report and requires no consumer manifest edit.

The suggested manifest spelling `[trust]` with `allow_assumptions_from = ["board_hal"]` is illustrative. The owner requested examples before choosing a policy.

The owner assigned dependency-edge trust approval and version rules to the build driver. The compiler work here covers lexical authority for `assume!`, checking the proposition and the executable body, and emitting each assumption's proposition, reason and source location for the driver.


### 2026-12-05, compiler and build-driver ownership

The compiler owns both source forms, the first-class erased proof and its
lexical authority. Lowering must preserve an identifiable assumption site in
the trusted body's Core certificate. Both checkers must verify that the site
belongs to this function, that its type is a proposition, and that its proof
cannot be used outside the site's scope except through ordinary proof
abstraction or a checked contract. An imported Core program must undergo the
same checks. There is no globally usable constant of type `(p : Prop) → p`.

The compiler also supplies the assumption's proposition, owning declaration,
source location and declared trust reason. The build driver applies the
consumer's dependency authorization policy to that information.
