# The compiler

- **Status:** accepted

The shape of the reference compiler, at the level of its stages and the
boundaries between them. Internal design is left to the work.

## Stages

```
source → parse → resolve → type-check → elaborate → check core → erase → generate code
                    ↓                        ↑
            package signature           proof search
```

| Stage | Output | Notes |
|---|---|---|
| Parse | Syntax tree | No macros |
| Resolve | Resolved tree | Names and imports; `for`, `using`, `?`, format literals and closures rewritten. The package signature comes from here, from declarations alone |
| Type-check | Typed tree | Types, interface implementations, modes, `.` through `Deref`; contracts attached; holes located |
| Elaborate | Core, with proof terms | Moves and copies, ends of scope, `pack` and `unpack`, permission arguments, joins. Proof search runs here and is not trusted |
| Check | A verdict | The core checker, which asks the kernel about each logical term |
| Erase | Erased core | Permissions, proofs and logical values removed. Generic code stays in dictionary form or is specialized |
| Generate | C | Later, machine code from the same erased core |

Errors a programmer sees come from the stages up to and including
elaboration ([diagnostics](diagnostics.md)). A rejection by the core
checker is a bug in the compiler.

## Fixed boundaries

- **The core is a serialized, versioned format** with one schema, from
  which the compiler's types and the Lean model's reader are both derived.
  It is the only thing a checker sees.
- **The checker and the kernel depend on nothing in the front end.** They
  build as a library and as a tool that reads core files.
- **Checking is done before specialization**, so a generic function is
  checked once.
- **Nothing assumes C** beyond the last stage.

## Who is trusted

The compiler is written in Rust and has its own core checker and kernel.
The Lean model in `lean/` is the reference for the core's rules. The two
are compared in continuous integration. A later mode may run the Lean
checker, linked in or as a tool, on the very program being built; the
boundaries above are what keep that possible.

The compiler's proof kernel is an independent implementation in Rust of
the logic's type theory. Lean's kernel is its reference. In continuous
integration, both check the same terms against the same claimed types and
logical environment, including declarations and axioms. Their verdicts
are compared on accepted and rejected examples, generated terms and
mutations; every term the Rust kernel accepts in the comparison is
exported and checked again by Lean. A disagreement is investigated against
the logic's rules, and a weakened checking rule must make the tests fail.
This comparison tests the Rust kernel; it does not prove its correctness.

The stages before the core have Lean references of their own, compared
with the compiler stage by stage: [lean references](lean-references.md).

## Keeping the checkers in agreement

| What | How |
|---|---|
| Verdicts | Both checkers on every program of the corpus and every package built |
| Reasons | Both report the rule that rejected; the rules are compared |
| Steps | Both write their state after each statement; the traces are compared |
| The boundary of acceptance | Accepted core programs changed in one small way; both must agree on each |
| All small programs | Every core program up to a small size, compared |
| Unexplored code | A fuzzer on the compiler's checker with the Lean checker as oracle |
| Behaviour | The compiled program against the Lean interpreter, and under sanitizers |
| The tests themselves | Each rule weakened in turn; a weakening no test notices is a missing test |
| Coverage | Each rule has a program accepted under it and one rejected by it alone |
| The kernel | The Rust kernel's verdicts compared with Lean on the same terms, claimed types and logical environment; every accepted term in the comparison checked again by Lean |
| The format | Writer and reader from one schema; round trips tested |

## Layout

One workspace, `compiler/`, with a crate for each stage: `syntax`,
`resolve`, `types`, `logic`, `core`, `elab`, `erase`, `backend_c`,
`driver`, and `testkit` for the shared test machinery. Every stage's output
can be printed from the command line.

## Order of work

From the core outward, because the core is the contract and has a
reference.

| | Deliverable |
|---|---|
| M0 | The core's schema and serialization; the Lean model's litmus programs as core files; a core checker that agrees with Lean on them |
| M1 | Erasure and C generation; the accepted programs run and match the Lean interpreter |
| M2 | Parser, resolution and types for the first slice |
| M3 | Elaboration of plain programs, end to end from source |
| M4 | Elaboration of ownership: linear types, `&` and `&mut`, `pack` and `unpack`, permissions, contracts |
| M5 | Proof terms and an independent Rust kernel, compared with Lean's kernel |
| M6 | Chosen programs from `litmus/` pass from source; one small real program runs |

The first slice is what the Lean model covers, without lifetimes: `u32` and
`bool`, structs, enums and `match`, functions with `&` and `&mut`
parameters, `let`, `if`, loops, linear types, a trusted one-cell memory
module, contracts over arithmetic, `assert`.

After it the language is widened along one real program, feature by
feature, in this order each time: the Lean model with its litmus and random
tests, then the compiler, then the comparison of the two. The
specification is corrected by what breaks.

## Language work ahead of the compiler

What a first release for single-threaded systems software still needs from
the design, in the order it is to be taken. Each is an
[issue](../issues/README.md).

1. [Cleanup on early exit](../issues/cleanup-on-early-exit.md).
2. [Functions callable in a constant](../issues/constant-functions.md).
3. A worked example that needs both and the binary operations of chapter 6:
   a package that decodes a length-prefixed column of `f32`, rejects
   truncated input, round-trips every bit pattern, releases its buffer on
   every error path, and is callable from C.
4. Text, second pass, and [what is left of iteration](../issues/iteration-leftovers.md).

After the first release, in no fixed order: threads, interface values and
function pointer types with contracts, invariants and shared mutation,
concurrent I/O, layout and views.
