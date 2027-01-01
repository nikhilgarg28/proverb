# RFC 0253: Ship C output with everything needed to link it

- **Status:** draft
- **Issue:** issues/c-link-recipe.md
- **Supersedes:** none

## Summary

Give a C project one directory with the public header, code and exact
compiler arguments. Here the publisher includes a static library they
may redistribute.

```sh
proverb build pkg --emit c-bundle --form single --include-native answer -o dist
```

```text
dist/
  include/api.h
  src/program.c
  lib/libanswer.a
  link.json
  link.rsp
```

From `dist/` the C project runs two commands on this Mac.

```sh
cc -std=c11 -Iinclude -c ../caller.c -o caller.o
cc caller.o @link.rsp -o host
```

The driver reads `@link.rsp` as arguments, in this example
`-std=c11 -Iinclude src/program.c lib/libanswer.a`. The C project
supplies `main`. It needs no Proverb installation or build cache.

## Motivation

The examples use `extern "C"` from [RFC 0248](https://github.com/nikhilgarg28/proverb/pull/1337).
Until its grammar migration lands, omit `"C"` for the measured commands
and the first build step below.

`pkg/src/main.prvb`

```proverb
import c "answer.h" {
    trusted "returns a number" fn native_answer() -> u32;
}

pub extern "C" fn probe() -> u32 { native_answer() }
fn main() -> u32 { if probe() == 42 { 0 } else { 1 } }
```

`pkg/Proverb.toml` names a static library built from `src/answer.c`.

```toml
[native.answer]
link = "answer"
kind = "static"
search = ["."]
```

`caller.c`

```c
#include "api.h"
int main(void) { return probe() == 42 ? 0 : 1; }
```

Today `proverb build pkg --backend c` builds a working executable if
`pkg/libanswer.a` is present. To give the same code to a C project on
the Mac, the publisher and caller do this by hand. Here `answer.h`
declares `uint32_t native_answer(void)` and the C function returns 42.

```sh
cc -c pkg/src/answer.c -o answer.o
ar rcs pkg/libanswer.a answer.o
proverb build pkg --emit header -o api.h
proverb build pkg --emit c -o single.c
cc -std=c11 caller.c single.c pkg/libanswer.a -o host
# Or compile the modules together.
proverb build pkg --emit c -o modules
cc -std=c11 caller.c modules/*.c pkg/libanswer.a -o host
```

Without the archive both links failed on `native_answer`. With it both
hosts exited 0. A system library needed `-lz`. A C++ archive needed
`-lc++` too. For a Rust crate the caller had to find the cached shim
archive and read `native.txt` for the rest of the link arguments.
[Measured commands and results](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/C.md).

The [driver](../../compiler/crates/driver/src/build_options.rs) emits
`exe`, `obj`, `c`, `header`, `clif` and `llvm-ir`. A `.c` path selects
one translation unit. A directory selects modules with internal headers.
Neither C form supplies a host `main`. There is no archive output. Packing
the object and Rust archive together currently takes another tool.

## Design

### Publish both C forms with a link recipe

[The command](../../spec/253-proposed-c-link-recipe.md) creates local
files. Existing `--emit c` and `--emit header` keep their meanings.
`link.json` lists the payload, its digests and what the recipient must
supply. `link.rsp` preserves the target driver's argument order.

| Option | When omitted |
|---|---|
| `--form single`, `modules` or `archive` | Write modules and internal headers, as for `--emit c` to a directory. |
| `--include-native ID` | Leave package libraries with the publisher. Record where the recipient must install them. |
| `--host SYMBOL` | Fail if an import needs a definition that no selected provider supplies. |
| Existing `--lib` or `--bin NAME` | Select each package's sole library or binary. Ask for a selector on ambiguity. |

Keep `-p` and `--workspace`. Each selects packages. Choose one root
crate per package with the same target selector. A binary uses its
package's library as a dependency under [`pkg.crate.own-library`](../../spec/17-packages.md#manifests-and-crate-selection).
Only selected roots contribute public entries to the header.

Repeat `--include-native` or `--host`
for more than one input. A package may contain a third-party archive.
Its location says nothing about redistribution rights.
Require an explicit request to copy it and report what was copied.
External headers stay with the publisher. In this example the generated
C declares `native_answer` from the checked prototype.

Before publication, validate the link and check the origin of each
symbol. The link must use Proverb's `probe` even if a native library
also defines that name.

### One final link

For two libraries that use Rust, publish from their sources together.

```sh
proverb build . -p left -p right --emit c-bundle --form archive -o dist
```

Check one workspace lock and build one Rust bridge. Link any shared
library crate once so both roots see the same statics. Put the compiled
objects and bridge members in a single indexed archive. Leave external
libraries and runtime flags in the recipe.

If a package selects two finished archives as native libraries, Proverb
can read their accompanying `link.json` files. When both identify a
separate Rust build, it rejects the pair and suggests the joint command.
The check also counts a bridge built by this command. If a host copies
an archive without its inventory, Proverb reports the Rust contents as
unknown. Proverb cannot see an extra archive added later by `cc`.
The C project must check the complete link.

### Build order

Start after steps 1 and 2 of RFC 0248's build.

1. Publish both C source forms for the package above with one static
   library. Move the directory, compile the C caller and check it exits 0.
2. Add host symbols, other native providers and the Rust bridge.
   Check callbacks, C++ runtimes and panics against the driver.
3. Publish archives and build multiple roots together. Check shared
   state and reject a pair of known independent Rust builds.

## Rules

| Rule | Examples |
|---|---|
| `cpack.command` | `litmus-packages/c-link-recipe/default-ok.accept.json`, `litmus-packages/c-link-recipe/command-ok.accept.json`, `litmus-packages/c-link-recipe/command-bad.reject.json`, `litmus-packages/c-link-recipe/default-bad.reject.json` |
| `cpack.target` | `litmus-packages/c-link-recipe/target-ok.accept.json`, `litmus-packages/c-link-recipe/target-bad.reject.json` |
| `cpack.publish` | `litmus-packages/c-link-recipe/publish-ok.accept.json`, `litmus-packages/c-link-recipe/publish-bad.reject.json` |
| `cpack.form` | `litmus-packages/c-link-recipe/header-ok.accept.json`, `litmus-packages/c-link-recipe/header-bad.reject.json` |
| `cpack.payload` | `litmus-packages/c-link-recipe/payload-ok.accept.json`, `litmus-packages/c-link-recipe/payload-bad.reject.json` |
| `cpack.recipe` | `litmus-packages/c-link-recipe/relocate-ok.accept.json`, `litmus-packages/c-link-recipe/relocate-bad.reject.json` |
| `cpack.arguments` | `litmus-packages/c-link-recipe/arguments-ok.accept.json`, `litmus-packages/c-link-recipe/arguments-bad.reject.json` |
| `cpack.inventory` | `litmus-packages/c-link-recipe/inventory-ok.accept.json`, `litmus-packages/c-link-recipe/inventory-bad.reject.json` |
| `cpack.validate` | `litmus-packages/c-link-recipe/validate-ok.accept.json`, `litmus-packages/c-link-recipe/validate-bad.reject.json` |
| `cpack.definition` | `litmus-packages/c-link-recipe/definition-ok.accept.json`, `litmus-packages/c-link-recipe/definition-bad.reject.json` |
| `cpack.providers` | `litmus-packages/c-link-recipe/archive-ok.accept.json`, `litmus-packages/c-link-recipe/archive-bad.reject.json` |
| `cpack.copy` | `litmus-packages/c-link-recipe/copy-ok.accept.json`, `litmus-packages/c-link-recipe/copy-bad.reject.json` |
| `cpack.headers` | `litmus-packages/c-link-recipe/headers-ok.accept.json`, `litmus-packages/c-link-recipe/headers-bad.reject.json` |
| `cpack.host` | `litmus-packages/c-link-recipe/host-ok.accept.json`, `litmus-packages/c-link-recipe/host-bad.reject.json` |
| `cpack.sources` | `litmus-packages/c-link-recipe/source-ok.accept.json`, `litmus-packages/c-link-recipe/source-bad.reject.json` |
| `cpack.graph` | `litmus-packages/c-link-recipe/graph-ok.accept.json`, `litmus-packages/c-link-recipe/graph-bad.reject.json` |
| `cpack.runtime` | `litmus-packages/c-link-recipe/runtime-ok.accept.json`, `litmus-packages/c-link-recipe/runtime-bad.reject.json` |
| `cpack.archive` | `litmus-packages/c-link-recipe/members-ok.accept.json`, `litmus-packages/c-link-recipe/members-bad.reject.json` |
| `cpack.location` | `litmus-packages/c-link-recipe/location-ok.accept.json`, `litmus-packages/c-link-recipe/location-bad.reject.json` |
| `cpack.metadata` | `litmus-packages/c-link-recipe/metadata-ok.accept.json`, `litmus-packages/c-link-recipe/metadata-bad.reject.json` |
| `cpack.final` | `litmus-packages/c-link-recipe/current-ok.accept.json`, `litmus-packages/c-link-recipe/unknown-ok.accept.json`, `litmus-packages/c-link-recipe/stale-ok.accept.json`, `litmus-packages/c-link-recipe/combine-ok.accept.json`, `litmus-packages/c-link-recipe/combine-bad.reject.json`, `litmus-packages/c-link-recipe/stale-bad.reject.json`, `litmus-packages/c-link-recipe/unknown-bad.reject.json`, `litmus-packages/c-link-recipe/current-bad.reject.json` |

## Interactions

Keep [manifest provider identities](../decisions/native-libraries-are-named-in-the-manifest.md),
RFC 0115's headers, exports and foreign caller obligations, and RFC 0228's
one Rust resolution. Rust selection follows RFC 0249. Assume distinct
bridge names and enforced target abort. The [issue](../../issues/c-link-recipe.md)
describes the trust changes and proposed checks.

## Alternatives

`proverb bundle-c` would make distribution more conspicuous. A separate
command would duplicate selection, target and lock options. Use
`build --emit c-bundle` for the same reason Rust uses `build --emit rust`.
Keep `--emit c` unchanged. Objects leave the final Rust build to the
consumer. An archive costs one build per target.

## Prior art

The driver already constructs a final executable link. Its native provider
selection and target compiler flags should feed publication too.

## Unresolved questions

[Three choices](../../issues/c-link-recipe.md) await Nikhil.

1. Use `build --emit c-bundle` and offer one final archive plus a recipe.
2. Refuse known independent Rust builds in one link and offer a joint build.
3. Keep C and C++ compilation outside the package manifest.
