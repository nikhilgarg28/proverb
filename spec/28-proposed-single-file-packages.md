# 28. Proposed: single-file packages (RFC 0026)

**Every rule in this chapter is from
[RFC 0026](../design/rfcs/0026-single-file-packages.md), which the owner
accepted on 2026-12-09. None is implemented yet.** These rules are to move
to chapter 17 after `pkg.root`, and the rules listed at the end of this
chapter are revised as given there; where a rule still shows its earlier
text in its own chapter, the revision here governs.

r[pkg.script]
A package command given a path to a `.prvb` file treats that file as a
single-file package, wherever the file is. No Proverb.toml is searched
for, and the package belongs to no workspace. The package has one crate,
an executable, whose root module is the file; it has no library, so no
package depends on it. Its root declares `fn main` as any executable root
does. `test` builds the crate with `cfg(test)` and runs its tests under
chapter 19. The package name is `package.name` from the frontmatter if
given, and otherwise the file stem with each character that is not
`XID_Continue` replaced by `_`; a result that is not a valid package
name under `pkg.manifest` is an error. `crate::` names the file's root
module; std and the prelude are found as for any package.
`package.publish` defaults to false, and README discovery does not apply.
`--manifest-path` naming a `.prvb` file selects it in the same way. A
command names at most one such file.

r[pkg.script.frontmatter]
A source file may begin with an embedded manifest. A leading byte-order
mark is ignored, and lines may end in `\r\n`. An optional first line
beginning with `#!` is a shebang and is ignored. After it,
and after blank lines only, an opening fence is a line of three or more
`-` followed by the infostring `proverb` and nothing else but trailing
whitespace. The manifest ends at the next line consisting of exactly as
many `-` as the opening fence, with only trailing whitespace. The lines
between are TOML. A fence line anywhere else outside a string or comment, a fence whose infostring is not
`proverb`, a second frontmatter, or an opening fence with no closing one
is a syntax error. Frontmatter is read only in a single-file package; in a
package with a Proverb.toml it is an error. A file with no frontmatter
has the empty manifest.

r[pkg.script.manifest]
The frontmatter is read as a Proverb.toml under chapter 17 except for
these differences. `package.name` is optional. The keys `lib`, `bin`,
`test`, `workspace`, `package.workspace`, `package.autolib`,
`package.autobins` and `package.autotests` are errors. A `path`
dependency, a `use "header.h"`, and every other manifest-relative or
root-relative path, including the local locations `pkg.lock` records,
are relative to the directory of the file as named, before symbolic
links are resolved. `cfg` and `features` declare the script's own options under
chapter 19.

r[pkg.script.modules]
A single-file package consists of its file alone. Inline modules
`mod name { .. }` are allowed at any depth under the rules of chapter 16.
A declaration `mod name;` and a `path` attribute on a module are errors.

r[pkg.script.lock]
The lock and the build output of a single-file package are kept in a
per-user cache directory, keyed by the file's canonical path. A command on
a script writes no file beside it. Locking options under `pkg.lock.locked`
and `pkg.lock.offline` apply to that lock.

## Revised rules

`pkg.root`: the sentence "Existing explicit loose-source/core modes remain
separate: they neither discover package manifests nor fetch imports
inferred from source names." is replaced by: "A path to a `.prvb` file,
given directly or by `--manifest-path`, selects a single-file package
under `pkg.script` instead of discovery. The explicit core mode remains
separate: it neither discovers package manifests nor fetches imports
inferred from source names. There is no other manifest-free mode."

`pkg.source`: for a single-file package, the root is the file named, and
the manifest-relative and boundary conditions on crate roots apply to it
as if its own directory held its manifest. A script inside another
package's directory crosses no boundary of that package, because it is
not part of it, and sees nothing of it.
