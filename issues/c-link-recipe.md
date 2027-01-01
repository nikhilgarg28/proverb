# What should a C caller receive from Proverb?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0253 and publishing linkable C packages
- **Rules:** `cpack.command`, `cpack.publish`, `cpack.form`, `cpack.payload`, `cpack.recipe`, `cpack.arguments`, `cpack.inventory`, `cpack.validate`, `cpack.providers`, `cpack.copy`, `cpack.host`, `cpack.sources`, `cpack.graph`, `cpack.runtime`, `cpack.archive`, `cpack.final`

## Question

[Draft](../design/rfcs/0253-c-link-recipe.md) · [Proposed chapter](../spec/253-proposed-c-link-recipe.md)

### 1. What should a C project receive?

```sh
proverb build pkg --emit c-bundle --form archive --include-native answer -o dist
```

**Recommend one final archive plus a link recipe.** Also offer the same
recipe with one C file or modules. Every form ships the public header.
The publisher builds for each target. The C project needs neither Cargo
nor a compiler cache. A bare archive cannot specify `-lz`, a C++ runtime
or a dynamic loader path. Objects plus a recipe allow more reuse but
move the final Rust build and its trusted inputs to the recipient.

**Use `build --emit c-bundle`.** It reuses package, target and lock
selection and parallels `build --emit rust`. A separate `bundle-c`
would signal publication but duplicate those options. Keep raw
`--emit c` for callers relying on its current files. Honor `publish = false`
and require permission to copy a package library.

### 2. What if both libraries use Rust?

```sh
proverb build . -p left -p right --emit c-bundle --form archive -o dist
```

**For the first release refuse two separately finished archives with
Rust and offer this joint build.** It needs both sources and one
workspace lock. A C project with only the archives must ask the
publisher for a joint build. Combining archives by hand can duplicate
panic handlers, allocators and globals. Unique bridge names do not
resolve those conflicts. A new manifest for combining workspaces
would require another resolution format.

### 3. Should a manifest name C or C++ source files?

```toml
[native.answer]
link = "answer"
kind = "static"
search = ["."]
```

**Keep library tables.** Compile `answer.cc` separately and declare its
runtime. This costs a separate build. A `sources` list would need target
compilers, flags, includes, rebuild rules and trust reporting. Directory
scanning can pick up a second `main`. The trial driver rejected `sources`
and lacked RFC 0115's `headers` search.

[Programs, link commands and two-archive trial](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/C.md)

## Existing decisions and trust

Keep [native libraries in the manifest](../design/decisions/native-libraries-are-named-in-the-manifest.md),
[the foreign boundary](../design/decisions/rfc-0115-accepted.md),
[one Cargo resolution](../design/decisions/cargo-lock-is-kept-in-proverb-lock.md)
and [process abort](../design/decisions/an-abort-ends-the-process.md).
No reversal proposed. Use the program's Rust selection policy, including
RFC 0249. No Rust source printer is needed.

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

### 2027-01-01, follow-up from the coordinator

Compare a build emission with a separate command. Recommend an explicit
refusal and joint build for independently finished libraries with Rust.
