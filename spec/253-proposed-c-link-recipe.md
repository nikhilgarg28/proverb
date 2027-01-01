# 253. Proposed: Publishing C source and libraries

[RFC 0253](../design/rfcs/0253-c-link-recipe.md) · [Decision issue](../issues/c-link-recipe.md)

## What the command writes

r[cpack.command]
`proverb build ROOT --emit c-bundle -o DIR` publishes modules unless `--form` selects `single`, `modules` or `archive`.

```sh
proverb build pkg --emit c-bundle --include-native answer -o dist
```

Use a new or empty directory. Leave it unchanged on failure.
The command creates local files for one platform and profile.
Plain `--emit c` still writes raw C.

r[cpack.target]
Each package selected under `pkg.workspace.selection` must have exactly one library or binary crate matching the existing target selector.

With no selector, count all its libraries and binaries. For a package
with both, use `--lib` or `--bin NAME`. The selector applies to every
selected member. Two members with just a library each need only
`-p left -p right`. Each selected crate is a root. Under
[`pkg.target` and `pkg.crate.own-library`](17-packages.md#manifests-and-crate-selection)
a binary depends on its package's library when present. That edge does
not select a second root. Preserve each target's features and trust approvals.

r[cpack.publish]
Reject a root whose package sets `publish = false` under `pkg.metadata`.

For example, a private application can still build its executable.

r[cpack.form]
Every form supplies `include/api.h` with exactly the approved C interface of the selected roots under `trust.abi.export` and RFC 0115.

A public `probe` belongs in this header. A private helper, a host `main`
and the module implementation headers do not. Refuse conflicting names.

r[cpack.payload]
Supply the complete implementation in the requested form.

| Form | Required files in addition to the header and recipe |
|---|---|
| `single` | One C11 translation unit |
| `modules` | All C11 units and their internal headers |
| `archive` | One indexed archive of target code |

## Publish both C forms with a link recipe

r[cpack.recipe]
The shipped build and link instructions must work after moving the directory to a host with the declared prerequisites.

For example, pass `src/program.c` relative to the bundle root. A path
to the publisher's cache fails this rule. Supply a usable invocation for
the target driver, with its quoting rules. On the Mac, compile the host
separately and run `cc caller.o @link.rsp -o host` from that directory.

r[cpack.arguments]
The versioned `link.json` records the ordered inputs and arguments needed by every emitted body for the selected target.

Include the working directory, target and ABI, profile, toolchain,
compile flags, include paths, units, objects, archives, framework
flags, runtimes, system libraries and loader requirements. Preserve
repeated arguments. Use the same selection as a final executable link.
For example, keep `-lc++` after an archive that needs it on the Mac.

r[cpack.inventory]
Before publication verify the identity of every input against the checked selection.

Record paths and digests for shipped files including response files,
excluding the inventory itself. Record external prerequisites separately.
A substituted archive or a target mismatch invalidates the recipe.
The consumer must check those inputs again. A direct `cc` call does
not verify the inventory.

r[cpack.validate]
Validate the target link with a live reference to every published symbol before releasing the directory.

Use the selected prerequisites. Supply a temporary definition with the
checked prototype only for an import explicitly left to the host.
Never ship these definitions. An empty archive must fail even if a sample caller uses
none of its members. Refuse a target without a reliable validation step.

r[cpack.definition]
Verify that each published name and each required external reference resolves to its intended definition in the validation link.

For example, the Proverb object must supply `probe`. A native archive
that satisfies the name instead makes the publication fail even if the
link succeeds. Check the target linker's record of selected definitions
or equivalent evidence. Reject ambiguity.

## Who supplies each import

r[cpack.providers]
Keep the exact provider selected for each native identity under `pkg.native.providers` and `pkg.native.link`.

Record origin, kind, target and runtime installation. A package archive
cannot be replaced by a system library of the same name. Check headers,
prototypes and layouts in target search order under `trust.import.check`
and RFC 0115. Reject conflicting providers before linking.

r[cpack.copy]
Copy a package provider and its required headers only when the publisher names it with `--include-native ID`.

Repeat the option for more providers. Record every copy in `link.json`.
Without it, list the required files, digests and relative locations.
For example, tell the recipient to put the selected archive at
`lib/libanswer.a` before invoking the recipe. Never copy a system
library. Record `-lz` for the system zlib.

r[cpack.headers]
List any external headers the recipient needs as prerequisites without copying them.

For example, `answer.h` lets Proverb check the prototype. The generated
C already declares `native_answer`, so this recipient needs no copy.
If a wrapper needs a vendor inline definition, record its include path,
version and digest. A header shared by two libraries stays external
even if both libraries are copied. Ship generated headers as usual.

r[cpack.host]
An imported symbol without a selected provider requires an explicit `--host SYMBOL` and a checked prototype.

Reject a host request for an export, an unknown name or a symbol
supplied by a selected provider. Without the option an unresolved
import is an error. `--host native_answer` says the C project defines it. A declaration in
`answer.h` alone supplies no definition. Check the references from
generated wrappers for macros and inline functions. They may require
no external symbol of their own.

r[cpack.sources]
Publication compiles no adjacent C or C++ source files.

`sources` in a native table stays an error. Compile `answer.cc` separately
and declare its library and runtime. Expose C functions. No C++ exception
may cross that boundary.

## One final link

r[cpack.graph]
Check all selected roots together under one workspace lock.

Select `-p left -p right` in the same workspace. Include each resolved
library crate once so a shared static has one address in the final link. Refuse independent
locks. Preserve the normal locked and offline modes.

r[cpack.runtime]
When the selected Proverb sources require Rust, build one target bridge from the combined Rust resolution.

Under `rust.resolve` recheck versions, features, layouts and contracts
against `Proverb.lock`. Require abort and one compatible runtime, panic
implementation and allocator where needed. A C publication alone
never adds Rust. Refuse incompatible inputs.

r[cpack.archive]
Include the target Rust bridge exactly once in the link for any form that needs it.

For either C form, ship the bridge archive and the remaining native
arguments. For `archive` include its members alongside the Proverb
objects. A nested archive is invalid. Preserve symbol resolution and
required members. Keep host, native and system requirements in the recipe.

r[cpack.location]
Place every shipped static archive at `lib/FILE` directly under the bundle root.

This includes the program archive, the bridge for either C form and
any copied native archives. Use distinct file names. For example,
`lib/libbridge.a` can be found through the bundle's `link.json`.
`deps/libbridge.a` cannot.

r[cpack.metadata]
For every shipped static archive, `link.json` records its relative path, digest, target, known roots and Rust bridge status.

Identify each known root by package identity, target kind and target
name. A library and binary may share a name. For example,
`left/link.json` identifies `left/lib/libleft.a` by
`lib/libleft.a` and its digest. Record `present` or `absent` for each
archive built here. When copying a provider, record its new path and
preserve its status. Record `unknown` for an unclassified input.

r[cpack.final]
Before the validation link, reject a second known Rust bridge among the selected providers and the current build.

Count the current build's bridge, if any. For a selected static provider
at `DIR/lib/FILE` within a package, read `DIR/link.json` if present.
Find `lib/FILE` in the inventory. Validate its target and digest.
Reject a malformed record, stale digest or target mismatch. A missing
inventory or a file with no record means `unknown`. Count each distinct provider marked
`present` once, even if repeated in the link or left for the recipient
to install. Read metadata only. Never execute input recipes.

For example, a package lists both providers below. Each directory
contains a complete archive publication with its own Rust bridge.

```toml
[native.left]
link = "left"
kind = "static"
search = ["left/lib"]

[native.right]
link = "right"
kind = "static"
search = ["right/lib"]
```

```text
Two selected archives each supply a Rust bridge.
  native.left   left/link.json records lib/libleft.a
  native.right  right/link.json records lib/libright.a
Build left and right together in their source workspace.
proverb build . -p left -p right --emit c-bundle --form archive -o dist
```

Report every unknown input. Its lack of a record alone never triggers
this refusal. Proverb cannot see extra files supplied later to a C linker.
The C project is responsible for those inputs and the final runtime
and allocator.
