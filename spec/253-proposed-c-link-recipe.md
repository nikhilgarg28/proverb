# 253. Proposed: Publishing C source and libraries

All choices in [RFC 0253](../design/rfcs/0253-c-link-recipe.md) are open.

## Publication

r[cpack.form]
`proverb bundle-c ROOT --form single|modules|archive -o DIR` checks
the selected roots for one target, profile and configuration. Publish
into a new or empty directory only after the whole package validates.
An unsupported target or incomplete publication is an error. Existing
`build --emit` commands retain their meanings.

Select packages under `pkg.workspace.selection`, with one `-p NAME` per
chosen member. Select each member's sole library or binary target. If
ambiguous, require `--lib NAME` or `--bin NAME:TARGET` for that member,
where NAME is the package. Each selected target retains its own visibility,
dependencies, features and trust approvals. This is a publication command
under `pkg.metadata`. Reject a selected root with `publish = false`.
Never upload anything. A manifest's publication setting alone gives no
permission to copy a provider.

Include `include/api.h` for exactly the approved C interface under
`trust.abi.export` and RFC 0115. No host entry point. Keep implementation
symbols private and module headers internal. Refuse colliding public names.
`single` supplies one C11 translation unit, `modules` all the units and
internal headers for the selected program, and `archive` a target archive
of compiled code. Each form includes the same public declarations and
requirements for external callers.

r[cpack.recipe]
Include a versioned `link.json` with the target and ABI, profile, checked
input identities, toolchain requirements, ordered argument arrays, files
and their digests. The plan builds the implementation separately from
the caller. It specifies the working directory, language modes, target
flags including stack protection where required, include paths, every
translation unit or object, archive order and repetitions, runtime and
system libraries, framework flags and loader requirements. Derive it
from the same selected inputs as an executable link, for the roots
actually published. Include everything referenced by emitted bodies.

Generate a directly usable invocation for the supported target driver.
For the Mac example `link.rsp` contains the C flags, exact generated
file names and ordered library arguments relative to the bundle root.
Keep paths relocatable, quote for that driver and never require a build
cache or shell expansion. Before publication, validate every shipped file,
including response files, against the inventory. The inventory excludes
itself. Test the recipe with references to every public symbol so an
archive cannot pass by supplying no members. Use the selected original
inputs for any prerequisites the recipient must install. Check those
prerequisites at the final link. A missing required input, changed digest
or incompatible target invalidates the recipe. The consumer must use matching inputs.
A direct C compiler invocation cannot enforce those checks.

## Native inputs

r[cpack.providers]
Apply `pkg.native.providers` and `pkg.native.link` across the selected
program. Resolve each declared provider once. Record its origin, kind
and target. Check headers, prototypes and layouts under `trust.import.check`
and RFC 0115 using the target compiler and the specified search order.
Use repeated `--include-native ID` to authorize copying a package
provider and its required headers. Otherwise list exact required package
artifacts, digests and installation slots to fill before invoking the
recipe. Never copy a system library. Preserve
the actual selection, including static archives and dynamic library
identity. Record runtime search paths and installation requirements.
Identify system or external prerequisites explicitly. A host-provided
import requires `--host SYMBOL`, repeatable. Take its prototype from the
checked import and publish it as a host requirement. Check the target link
with all selected objects and providers, allowing only declared host
requirements to remain unresolved. Check references from generated wrappers
for macros and inline functions, which may require no symbol of their own.
Reject other unresolved imports and conflicting providers. Never substitute a
different library or infer a provider from a header.

r[cpack.sources]
Only declared providers and explicit host obligations supply imported
functions. Publishing does not compile adjacent C or C++ sources. A
`sources` key in a native table remains an error. To use package C or C++,
build a library for the target first, list it and any required runtime
in the manifest, and expose a C interface. Exceptions must never cross it.

## Composition

r[cpack.final]
All selected Proverb roots for one final C program are checked and built together.
Multiple roots require one workspace lock under `pkg.lock`. Refuse
independent workspaces and request a common workspace and joint resolution.
Never splice lock files. Resolve transitive dependencies once. Deduplicate the same resolved
package and its storage. Check one combined selection of exports, native
providers and target runtime. A shared dependency cannot acquire two
copies of a static. Reject incompatible providers before linking.

If Rust is present, apply `rust.resolve` to the union. Honor the Cargo
resolution in `Proverb.lock` and the ordinary lock and offline modes.
Recheck all affected packages against the actual versions, features,
layouts, target and contracts. Reject identities Cargo cannot
represent in that lock. Build one target bridge
for the combined graph, enforcing abort and one compatible runtime,
panic implementation and allocator where needed. Never add Rust solely
because the output is for C.

For either source form, include that bridge archive once and record the
remaining native link arguments. For archive output, combine the target
objects and the Rust archive's members into a single indexed archive,
preserving required objects and symbol resolution. Do not nest archives.
Keep system, dynamic and separately supplied native dependencies in the
recipe. Refuse targets that cannot preserve these requirements.

Mark each publication as final for its root set. Reject a request to
compose independently finalized Rust-bearing publications, an opaque
second Rust runtime or an incompatible allocator. Name both inputs and
request their roots in one publication. A foreign linker cannot enforce
this rule. The C host must disclose and honor runtime requirements.
