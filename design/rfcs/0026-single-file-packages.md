# RFC 0026: Single-file packages

- **Status:** draft
- **Issue:** issues/single-file-packages.md
- **Supersedes:** none

## Summary

A source file named directly by a command is a package of its own: one
executable crate whose root is that file, with an optional manifest
embedded at its top. This replaces the compiler's loose-source mode, in
which a source path or `--loose` directory without a Proverb.toml is read
as legacy directory modules. After this RFC every program is a package:
either a directory with a Proverb.toml or one `.prvb` file. There is one
grammar, the one chapter 16 already specifies; the parser's
legacy-module switch goes away.

The design follows Rust's single-file packages (cargo-script, RFC 3424,
and frontmatter, RFC 3503), which are not yet stable in Rust. Where this
RFC differs, it says so.

Accepting it authorizes: the proposed rules of
[chapter 28](../../spec/28-proposed-single-file-packages.md); the revision
of `pkg.root` given there; removing the loose-source mode and `--loose`
from the driver; and, in the build PR that does so, adding `fn main() {}`
to every single-source litmus example that has no `main`, so that each
remains a valid script with an unchanged verdict.

Nothing here has run. The package cases are paper examples; the ones
with frontmatter or file modules await the parser.

## Motivation

The owner asked (2026-12-09) to remove the fallback in which a directory
without a manifest is a tree of directory modules, and to adapt Rust's
single-file scripts instead. Today:

- chapter 16 says modules are declared, inline or by `mod name;`, and
  that a directory introduces no names (`mod.module`, `mod.no-declaration`);
- the compiler still reads a source path given without a manifest in a
  legacy mode, where `mod` is rejected ("Proverb has no `mod`
  declaration") and a module is a directory;
- every single-source litmus example and every `proverb run file.prvb`
  goes through that legacy mode.

So a small program has no way to be written under the accepted module
rules without a Proverb.toml beside it, and the compiler carries two
grammars. A script fixes both:

```proverb
#!/usr/bin/env -S proverb run
---proverb
[dependencies]
helper = { path = "../helper" }
---

mod table {
    pub fn row(n: u32) -> u32 { n * 2u32 }
}

fn main() {
    let x = helper::value();
    let y = table::row(x);
}
```

## Design

### What is a script

`proverb check|build|run|test path/name.prvb` names a file. That file is
a single-file package wherever it is: inside another package's directory
or not. No Proverb.toml is searched for, and the script is never a member
of a workspace. This is Rust's rule: the command, not the location,
decides. A package's own source files are reached through the package,
by naming its directory or manifest.

The package has one crate, an executable, whose root is the file. It
needs `fn main` at its root, as any executable does. It has no library:
nothing can depend on a script. `proverb test name.prvb` builds the same
crate with `cfg(test)` and runs its `#[test]` functions under the testing
rules of chapter 19.

The package name is the file stem with characters that are not
`XID_Continue` replaced by `_`; `my-tool.prvb` is `my_tool`. A
frontmatter `package.name` overrides it. The crate name follows from the
package name as for any package (`pkg.manifest`).

### Frontmatter

The file may begin with an embedded manifest:

```text
#!optional shebang line
---proverb
<TOML>
---
```

- An optional first line starting with `#!` and not `#![` is a shebang
  and is ignored.
- The opening fence is the first line after it (blank lines allowed
  before it): three or more `-`, then the infostring `proverb`, with
  nothing else on the line but trailing whitespace.
- The closing fence is a line of exactly as many `-` as the opening one.
  A longer fence lets the TOML hold a line of three dashes.
- The text between is TOML, read as a Proverb.toml would be.
- Only one frontmatter, only at the top. A fence later in the file, a
  fence with another or no infostring, or an unclosed fence is a syntax
  error.

Rust accepts an empty infostring (`---`) as Cargo's; this RFC requires
`proverb`, the owner's choice.

A script without frontmatter has the empty manifest: no dependencies, no
user cfg, no features.

### What the frontmatter may hold

Allowed: `manifest-version`, `[package]` (with `name` optional),
`[dependencies]`, `[dev-dependencies]`, `[target.*]` dependencies,
`[cfg]`, `[features]`, `[patch]`.

Rejected, each an error naming the key: `[lib]`, `[bin]`, `[test]`,
`[workspace]`, `package.workspace`, `package.autolib`,
`package.autobins`, `package.autotests`. These describe targets or
workspaces, which a script does not have. This matches Cargo's list,
which also rejects build scripts and `links`; Proverb's manifest has no
build script and already rejects `build`.

Cargo's documentation says nothing of `[features]` in a script; allowing
`[cfg]` and `[features]` lets a script use the cfg rules of chapter 19
with declared options, as a package does.

A `path` dependency is relative to the script's directory.

### Modules

A script is one file. Inline modules (`mod name { .. }`) are allowed at
any depth, with the ordinary visibility rules. `mod name;` and
`#[path = ..]` are errors: they load other files, and a program of
several files is a package. This is where Proverb is stricter than Rust,
whose scripts may load module files: one file is what makes a script
self-contained, and a package costs one manifest line.

### Lock file and build output

The lock file and the build output of a script live in a per-user cache
directory, keyed by a hash of the script's canonical path. Nothing is
written beside the script. This is Cargo's choice (the lock file is placed
in the target directory, by default `$CARGO_HOME/target/<hash>`). A
script that wants a lock file under version control is made into a
package.

### What is removed

- The driver's loose-source mode: a source path or `--loose` directory
  checked without a manifest, with directory modules. `--loose` is
  removed. A directory path without a Proverb.toml at or above it is an
  error, as `pkg.root` already says.
- The parser's legacy mode and its "Proverb has no `mod`" diagnostic.
  `mod` is always a declaration.
- `pkg.root`'s sentence keeping "existing explicit loose-source/core
  modes" separate is replaced by the script rule.

### Single-source examples

Each `litmus/**/*.prvb` example becomes a script with no frontmatter.
The build PR that removes the loose mode adds `fn main() {}` at the end of
each example that has none, so that each stays a valid executable crate.
Appending a line moves no `//~` annotation, and no example's verdict
changes: an empty `main` uses nothing. An example whose expected
diagnostic is the legacy "no `mod`" error, if any, is rewritten in that PR
with its reason recorded. The `--std` option, which selects a standard
library source directory for compiler development, stays: std declares
its modules already.

## Rules

| Rule | Examples |
|---|---|
| `pkg.script` | `litmus-packages/single-file/script-hello.accept.json`, `litmus-packages/single-file/script-inside-package.reject.json`, `litmus-packages/single-file/script-no-main.reject.json`, `litmus-packages/single-file/script-name-from-stem.accept.json` |
| `pkg.script.frontmatter` | `litmus-packages/single-file/frontmatter-dependency.accept.json`, `litmus-packages/single-file/frontmatter-after-code.reject.json`, `litmus-packages/single-file/frontmatter-other-infostring.reject.json` |
| `pkg.script.manifest` | `litmus-packages/single-file/frontmatter-cfg.accept.json`, `litmus-packages/single-file/frontmatter-lib-table.reject.json` |
| `pkg.script.modules` | `litmus-packages/single-file/inline-modules.accept.json`, `litmus-packages/single-file/file-module.reject.json` |
| `pkg.script.lock` | `litmus-packages/single-file/frontmatter-dependency.accept.json`, `litmus-packages/single-file/script-hello.accept.json` |
| `pkg.root` | `litmus-packages/single-file/script-inside-package.reject.json`, `litmus-packages/single-file/script-hello.accept.json` |

`pkg.root` is revised, as chapter 28 gives. `pkg.script.lock` says where files go, which no verdict shows; its
examples are scripts whose acceptance does not depend on a file beside
them. Its rejection side has no example.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | None |
| Ownership and permissions | None |
| Erasure and runtime behavior | A script is an executable crate; `main` runs as for any executable |
| Modules, compilation and caching | One grammar. A script is one crate of one file; inline modules only. Build output and lock in a per-user cache keyed by the script's path |
| C interoperability | A script may `use "header.h"` as any crate; the header path is relative to the script |
| Diagnostics | New: frontmatter placement and fence errors, rejected manifest keys, `mod name;` in a script, a script without `main`. Removed: "Proverb has no `mod` declaration" |
| Trust model and Lean model | None; the Lean model reads core programs, not packages |

## Alternatives

**Keep the loose mode.** Two grammars and a module rule that only
manifest packages follow. The owner rejected it.

**A script may be a library** (checked without `main`). This would spare
the litmus migration. The owner chose Rust's rule: a script is an
executable.

**A file inside a package is part of that package** unless it has
frontmatter. Closer to today's `proverb check src/codec`, but the same
command would mean two things by location. The owner chose Rust's rule.

**Let a script load module files.** Rust allows it. It makes "one file"
false and the cache key ambiguous; a package is one manifest line away.

**Write the lock file beside the script.** Reproducible, but it litters
directories of small tools and is not what Cargo does. A package gets a
lock file.

**Fence `---` without an infostring.** Rust allows it for Cargo. The
owner chose `---proverb`, which leaves `---` free for other tools.

## Prior art

- Rust [RFC 3424](https://rust-lang.github.io/rfcs/3424-cargo-script.html)
  (cargo-script) and [RFC 3503](https://rust-lang.github.io/rfcs/3503-frontmatter.html)
  (frontmatter); the current behavior is in Cargo's
  [unstable `script` feature](https://doc.rust-lang.org/nightly/cargo/reference/unstable.html#script):
  name from the slugified stem, edition defaulted with a warning, the
  rejected tables listed above, the lock file in the target directory,
  workspaces not supported. Its stabilization is a
  [2026 project goal](https://goals.rust-lang.org/2026/cargo-script.html).
- Go's `go run file.go` and Python's inline script metadata (PEP 723)
  also embed a dependency list in a comment block; Proverb's fence is
  syntax, like Rust's.

## Unresolved questions

None. The owner decided S1 to S5 on 2026-12-09; see
[single-file-packages](../../issues/single-file-packages.md).

Implementation sequence, in one build PR after acceptance:

1. Lexer: shebang and frontmatter at the top of a file, as trivia with
   its own token; the fence errors.
2. Driver: a `.prvb` path selects script mode; read the frontmatter
   through the manifest reader with the script restrictions; the cache
   directory.
3. Remove loose mode, `--loose`, the parser's legacy switch and its
   diagnostic; the package fixture checker parses every source in one
   mode.
4. Add `fn main() {}` to the single-source litmus examples without one.
5. Driver tests: each package case of this RFC as a real script.
