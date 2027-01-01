# 253. Proposed: Publishing C source and libraries

[RFC 0253](../design/rfcs/0253-c-link-recipe.md) · [Decision issue](../issues/c-link-recipe.md)

## What the command writes

r[cpack.command]
`proverb build ROOT --emit c-bundle --form single|modules|archive -o DIR` publishes the selected targets for one target platform, profile and configuration.

```sh
proverb build pkg --emit c-bundle --form modules --include-native answer -o dist
```

Use `pkg.workspace.selection`. Choose the only library or binary where
unambiguous. Otherwise require `--lib NAME` or `--bin NAME:TARGET` for
that member. Keep each target's visibility, features and trust approvals.
Use a new or empty directory. Leave it unchanged on failure. The command
creates local files. Plain `--emit c` still writes raw C.

r[cpack.publish]
Reject a selected root with `publish = false` under `pkg.metadata`.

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

Use the selected prerequisites. For each declared host symbol supply
a check-only definition with the checked prototype. Never ship those
definitions. An empty archive must fail even if a sample caller uses
none of its members. Refuse a target without a reliable validation step.

## Who supplies each import

r[cpack.providers]
Keep the exact provider selected for each native identity under `pkg.native.providers` and `pkg.native.link`.

Record origin, kind, target and runtime installation. A package archive
cannot be replaced by a system library of the same name. Check headers,
prototypes and layouts in target search order under `trust.import.check`
and RFC 0115. Reject conflicting providers before linking.

r[cpack.copy]
Copy a package provider and its required headers only when the publisher names it with `--include-native ID`.

Repeat the option for more providers. Otherwise identify the exact
inputs, digests and installation slots. Never copy a system library.
For example, record `-lz` for the system zlib.

r[cpack.host]
An imported symbol without a selected provider requires an explicit `--host SYMBOL` and a checked prototype.

`--host native_answer` says the C project defines it. A declaration in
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

Select `-p left -p right` in the same workspace. Resolve each shared
package once so a shared static has one address. Refuse independent
locks. Preserve the normal locked and offline modes.

r[cpack.runtime]
When the selected program uses Rust, build one target bridge from the combined Rust resolution.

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

r[cpack.final]
Refuse to combine two separately finished Proverb archives that both contain Rust.

```text
left.a and right.a both contain Rust. Rebuild from both roots together.
proverb build . -p left -p right --emit c-bundle --form archive -o dist
```

Identify the root set and runtime in each publication. The publisher
can reject known conflicts. A C linker need not detect them. The host
must disclose a second runtime or incompatible allocator. If the
original roots are unavailable, the joint build cannot proceed.
