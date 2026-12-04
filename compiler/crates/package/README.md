# Package source primitives

This crate resolves Git references and release candidates for the package
resolver. It reads tracked tree entries and blobs from a bare repository,
retains complete commit IDs and reuses cached commit objects offline. A
reference is resolved before acquisition. Worktree filters and archive
attributes have no effect on the bytes read.

The release solver handles one verified source family. It retains a
satisfying selection, unifies compatible release lines, allows incompatible
lines to coexist and checks required features when admitting a candidate.
The manifest driver validates Git selection syntax and the known GitHub
repository boundary before any acquisition.

Manifest resolution uses a Cargo-style versioned `Proverb.lock`. Its package
records identify Git sources by full commit and SHA-256 of the tracked package
tree. `--locked` checks an existing lock, `--offline` reads cached sources,
and `--frozen` combines both. `proverb update` refreshes source selections
without compiling. See the [format decision](../../../issues/git-source-wire-formats.md).

```sh
proverb check            # resolve and write or reuse Proverb.lock
proverb build --locked   # keep the recorded graph, acquiring a missing commit if needed
proverb build --frozen   # require the same graph and use only the local cache
proverb update           # refresh Git branch, tag, and release selections
```

The owning workspace writes the lock and keeps Git objects and verified snapshots
under `target/proverb-cache/git`. A package with an independent domain identity
uses `curl` for HTTPS discovery. Git acquisition uses the `git` executable.
Tracked package checksums cover relative paths, file contents and executable bits.
Source locks identify these inputs. Toolchains and native libraries have separate
reproducibility requirements.

Run `cargo test -p proverb-package` in `compiler/`. The transfer tests use a
local Git repository and exercise annotated release tags, moved refs and
cached reads while offline.
