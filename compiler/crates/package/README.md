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

Integration with manifest builds depends on the open decision about
portable discovery, source digests and locks. See the
[proposed formats](../../../issues/git-source-wire-formats.md).

Run `cargo test -p proverb-package` in `compiler/`. The transfer tests use a
local Git repository and exercise annotated release tags, moved refs and
cached reads while offline.
