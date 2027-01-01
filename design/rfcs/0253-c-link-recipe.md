# RFC 0253: Ship C output with everything needed to link it

- **Status:** draft
- **Issue:** issues/c-link-recipe.md
- **Supersedes:** none

## Summary

`pkg/src/main.prvb`

```proverb
import c "answer.h" {
    trusted "returns a number" fn native_answer() -> u32;
}

pub extern fn probe() -> u32 { native_answer() }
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

## Motivation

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

Build `libanswer.a` as above. Then give the C project `dist/`.

```sh
proverb build pkg --emit c-bundle --form modules --include-native answer -o dist
cd dist
cc -std=c11 -Iinclude -c ../caller.c -o caller.o
cc caller.o @link.rsp -o host
./host
```

The [proposed command](../../spec/253-proposed-c-link-recipe.md)
includes the same public header, generated C files and `lib/libanswer.a`.
`link.json` identifies the files and prerequisites. `link.rsp` supplies
the ordered arguments for the Mac compiler driver. Use `--form single`
for one C file. Its response file could read
`-std=c11 src/program.c lib/libanswer.a`. Use `--form archive` to
supply compiled code. All three keep `main` in the C project.

### One final link

If two libraries use Rust, build them together from their sources.

```sh
proverb build . -p left -p right --emit c-bundle --form archive -o dist
```

Resolve both roots in one workspace. Recheck their combined dependencies
and build one Rust bridge. Ship one archive with a recipe for the
remaining native link. Refuse two independently finished archives
containing Rust. A linker can accept both without establishing that
the program has one compatible runtime.

## Rules

| Rule | Examples |
|---|---|
| `cpack.command` | `litmus-packages/c-link-recipe/command-ok.accept.json`, `litmus-packages/c-link-recipe/command-bad.reject.json` |
| `cpack.publish` | `litmus-packages/c-link-recipe/publish-ok.accept.json`, `litmus-packages/c-link-recipe/publish-bad.reject.json` |
| `cpack.form` | `litmus-packages/c-link-recipe/header-ok.accept.json`, `litmus-packages/c-link-recipe/header-bad.reject.json` |
| `cpack.payload` | `litmus-packages/c-link-recipe/payload-ok.accept.json`, `litmus-packages/c-link-recipe/payload-bad.reject.json` |
| `cpack.recipe` | `litmus-packages/c-link-recipe/relocate-ok.accept.json`, `litmus-packages/c-link-recipe/relocate-bad.reject.json` |
| `cpack.arguments` | `litmus-packages/c-link-recipe/arguments-ok.accept.json`, `litmus-packages/c-link-recipe/arguments-bad.reject.json` |
| `cpack.inventory` | `litmus-packages/c-link-recipe/inventory-ok.accept.json`, `litmus-packages/c-link-recipe/inventory-bad.reject.json` |
| `cpack.validate` | `litmus-packages/c-link-recipe/validate-ok.accept.json`, `litmus-packages/c-link-recipe/validate-bad.reject.json` |
| `cpack.providers` | `litmus-packages/c-link-recipe/archive-ok.accept.json`, `litmus-packages/c-link-recipe/archive-bad.reject.json` |
| `cpack.copy` | `litmus-packages/c-link-recipe/copy-ok.accept.json`, `litmus-packages/c-link-recipe/copy-bad.reject.json` |
| `cpack.host` | `litmus-packages/c-link-recipe/host-ok.accept.json`, `litmus-packages/c-link-recipe/host-bad.reject.json` |
| `cpack.sources` | `litmus-packages/c-link-recipe/source-ok.accept.json`, `litmus-packages/c-link-recipe/source-bad.reject.json` |
| `cpack.graph` | `litmus-packages/c-link-recipe/graph-ok.accept.json`, `litmus-packages/c-link-recipe/graph-bad.reject.json` |
| `cpack.runtime` | `litmus-packages/c-link-recipe/runtime-ok.accept.json`, `litmus-packages/c-link-recipe/runtime-bad.reject.json` |
| `cpack.archive` | `litmus-packages/c-link-recipe/members-ok.accept.json`, `litmus-packages/c-link-recipe/members-bad.reject.json` |
| `cpack.final` | `litmus-packages/c-link-recipe/combine-ok.accept.json`, `litmus-packages/c-link-recipe/combine-bad.reject.json` |

## Interactions

Keep [manifest provider identities](../decisions/native-libraries-are-named-in-the-manifest.md),
RFC 0115's headers, exports and foreign caller obligations, and RFC 0228's
one Rust resolution. Assume distinct bridge names and enforced target abort.
Rust selection follows RFC 0249. The examples use today's C spelling.
RFC 0248's syntax migration would insert `"C"`. Neither the printer
nor the bridge fixes are part of this design.
The [issue](../../issues/c-link-recipe.md) describes the proposed trust
change and checks. No core change.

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
2. Refuse separately finished Rust archives and offer the joint build.
3. Keep C and C++ compilation outside the package manifest.
