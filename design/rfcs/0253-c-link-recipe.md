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
[Measured commands and results](https://github.com/nikhilgarg28/proverb/blob/eb4a6a82197d4193cf5437ed506d617f65bbf00c/spikes/rust-output/C.md).

The [driver](../../compiler/crates/driver/src/build_options.rs) emits
`exe`, `obj`, `c`, `header`, `clif` and `llvm-ir`. A `.c` path selects
one translation unit. A directory selects modules with internal headers.
Neither C form supplies a host `main`. There is no archive output. Packing
the object and Rust archive together currently takes another tool.

## Design

**All choices are open.** The [proposed chapter](../../spec/253-proposed-c-link-recipe.md)
applies to a new publication command. The same sources would work as follows.

```sh
proverb bundle-c pkg --form modules --include-native answer -o dist
# In the C project, put dist/ next to caller.c.
cd dist
cc -std=c11 -Iinclude -c ../caller.c -o caller.o
cc caller.o @link.rsp -o host
./host
```

**Publish both C forms with a link recipe.** Change `modules` to `single`
for one C file. Both give the caller `include/api.h`, the selected C,
`lib/libanswer.a` when distributable, a description of what must be
installed and the ordered arguments to compile and link. `archive` gives
the same interface with precompiled code. For example the single-file
recipe on this Mac could contain `-std=c11 src/program.c lib/libanswer.a`.
No scan for sources, cache lookup or second header command is needed.

**One final link.** For two Proverb libraries using Rust, the publisher
would run `proverb bundle-c . -p left -p right --form archive -o dist`
in their shared workspace. Resolve and check one program. Ship one final archive
and one recipe. Do not combine two separately finished Rust runtimes.

## Rules

| Rule | Examples |
|---|---|
| `cpack.form` | `litmus-packages/c-link-recipe/header-ok.accept.json`, `litmus-packages/c-link-recipe/header-bad.reject.json` |
| `cpack.recipe` | `litmus-packages/c-link-recipe/relocate-ok.accept.json`, `litmus-packages/c-link-recipe/relocate-bad.reject.json` |
| `cpack.providers` | `litmus-packages/c-link-recipe/archive-ok.accept.json`, `litmus-packages/c-link-recipe/archive-bad.reject.json` |
| `cpack.sources` | `litmus-packages/c-link-recipe/source-ok.accept.json`, `litmus-packages/c-link-recipe/source-bad.reject.json` |
| `cpack.final` | `litmus-packages/c-link-recipe/combine-ok.accept.json`, `litmus-packages/c-link-recipe/combine-bad.reject.json` |

## Interactions

Keep [manifest provider identities](../decisions/native-libraries-are-named-in-the-manifest.md),
RFC 0115's headers, exports and foreign caller obligations, and RFC 0228's
one Rust resolution. Assume distinct bridge names and enforced target abort.
Neither bridge fix belongs here. No dependency on Rust source output.
The [issue](../../issues/c-link-recipe.md) describes the proposed trust
change and checks. No core change.

## Alternatives

Bare source and objects stay available. They leave the caller to reconstruct
the link. Thin objects with a recipe are easier to rebuild but require the
consumer to complete the Rust build. An archive is convenient for a C build
and specific to a target.

## Prior art

The driver already constructs a final executable link. Its native provider
selection and target compiler flags should feed publication too.

## Unresolved questions

[Three choices](../../issues/c-link-recipe.md) block acceptance. The
examples judge proposed publications or requests inside virtual packages.
They have not run.
