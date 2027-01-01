# What should a C caller receive from Proverb?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0253 and publishing linkable C packages
- **Rules:** `cpack.form`, `cpack.recipe`, `cpack.providers`, `cpack.sources`, `cpack.final`

## Question

Which distribution contract should [RFC 0253](../design/rfcs/0253-c-link-recipe.md)
offer? All three choices are open. The [proposal](../spec/253-proposed-c-link-recipe.md)
keeps the existing raw emissions.

1. **What does a C project link?** Recommend a target archive and a
   recipe for the remaining inputs. Offer the same recipe with a single
   C file or modules. Ship the public header in all three. This costs a
   publication per target, but an ordinary C build can consume it without
   Cargo or the publisher's cache. Recommend an explicit `bundle-c`
   command honoring `publish = false`, opt-in copying of package providers
   and explicit host symbols. Automatically adding files beside every
   raw emit would change existing output paths and copy inputs by default. Thin objects plus a recipe for a later
   joint build allow more reuse. They require locked inputs, toolchains
   and another trusted step on the recipient's machine. A raw archive
   alone cannot specify `-lz`, C++ runtime selection or dynamic loading.
2. **Two libraries both use Rust.** Recommend one publication from the
   original roots. Resolve together and recheck before making the final
   archive. If only independent final archives are available, refuse.
   The cost is access to both build
   graphs and a common workspace lock.
   A separate distribution manifest could instead select the joint graph
   across workspaces, at the cost of another resolution format. A simpler first release could
   reject any second Rust-bearing root. Concatenating two finished archives
   leaves two potential panic runtimes, allocators and sets of globals.
   Distinct names do not establish a compatible program. In the
   [two-library trial](https://github.com/nikhilgarg28/proverb/blob/eb4a6a82197d4193cf5437ed506d617f65bbf00c/spikes/rust-output/C.md#two-archives)
   forced loading diagnosed duplicate runtime symbols. Rerun with separate
   bridge names before relying on a particular linker outcome.
3. **Can the manifest list C and C++ sources?** Recommend keeping the
   existing library tables. Build `answer.cc` into `libanswer.a` outside
   Proverb and declare its C++ runtime. This costs a separate build.
   Alternatively accept explicit source lists with language, target,
   compiler options, include dependencies, rebuild keys, trust reporting
   and C++ runtime selection. It would expand `pkg.native.link` and
   the trusted build. Implicit scanning can pick up a second `main` or an
   unrelated implementation. The current driver rejects `sources` and
   still lacks the `headers` search of accepted RFC 0115.

## Existing decisions and trust

Keep [native libraries in the manifest](../design/decisions/native-libraries-are-named-in-the-manifest.md),
[the foreign boundary](../design/decisions/rfc-0115-accepted.md),
[one Cargo resolution](../design/decisions/cargo-lock-is-kept-in-proverb-lock.md)
and [process abort](../design/decisions/an-abort-ends-the-process.md).
No reversal proposed. Use the program's Rust selection policy, including
pending RFC 0249 when applicable. No Rust source printer is needed.

On acceptance extend `trusted.backend` for selection, relocatable recipes,
archive construction and target validation. Preserve `trusted.rust-bridge`
and the existing header, foreign caller and target assumptions. Report
the actual providers, any required host symbols and the runtime the host
must use. External inputs and the final host link remain trusted. Hashes
identify inputs. They cannot prove contracts, rights to redistribute or
the absence of another runtime hidden in arbitrary native code.

## Verification before shipping

Start with both C forms, then archive publication and joint roots. Move
each package off the build tree and link a fresh C caller without access
to the cache. Compare results with the driver for the [small programs](https://github.com/nikhilgarg28/proverb/pull/1331).
Include system, static, dynamic and C++ providers, Rust calls, callbacks
and worker aborts. Delete a module, substitute an archive, omit a runtime
flag, change the target and try conflicting providers. Each must fail
at validation or link. Check both root orders with compatible identities for `11 22`, one shared
static and one selected Rust runtime. Refuse two finished Rust archives.
These are proposed checks. No bundle command exists.

## Log

### 2027-01-01, Rust output project thread

The coordinator requested a separate C distribution design after the
RFC 0248 draft opened. Bridge symbol uniqueness and enforcing the target
panic strategy are separate work. This draft assumes both fixes.
