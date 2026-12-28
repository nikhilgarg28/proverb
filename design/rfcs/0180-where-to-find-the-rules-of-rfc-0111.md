# RFC 0180: Where to find the rules of RFC 0111

- **Status:** draft
- **Issue:** issues/repr-and-transmute-build.md
- **Supersedes:** none

## Summary

Fold the accepted rules of [RFC 0111](0111-repr-and-transmute.md)
into the chapters they amend. Keep [chapter 111](../../spec/111-proposed-fixed-layouts.md)
as an index so links from the design discussion still work.

## Motivation

A reader looking up a generic call in chapter 18 encounters the old
restriction on using the expected result. For example, in
[the result-index example](../../litmus/fn-contract/result-index-from-context.accept.prvb),
the required return type supplies the lifetime of the contract. The
amendment in chapter 111 already permits this. The rule at the point
of use should give the same answer.

## Design

Put layouts and type identity in chapter 2, conversions and views in
chapter 6, and the byte classes, tagged pointers and memory operations
in chapter 9. Apply the amendments to the rules in place, including
the grammar, inference, proof search and lifetime rules. Point the
diagnostic pages at the new locations.

Keep the rule identifiers and example citations. The existing decisions
about syntax, proofs, runtime behavior and trust all stand. The build
and its tests belong to [PR 914](https://github.com/nikhilgarg28/proverb/pull/914).

## Rules

None. This is an editorial change to existing rules.

## Reworded rules

The table includes rules moved without a wording change and rules
whose following section heading changes. The repository checks the
text from one rule marker to the next, including headings.

| Rule |
|---|
| `asm.exact` |
| `builtin.syntax` |
| `bytes.class` |
| `bytes.class.derive` |
| `bytes.order` |
| `bytes.value` |
| `coerce.inner` |
| `coerce.match` |
| `coerce.value` |
| `const.expr` |
| `fn.contract.determined` |
| `fn.contract.determined.gives` |
| `fn.contract.find` |
| `layout.offset` |
| `layout.repr` |
| `layout.repr.align` |
| `layout.repr.c` |
| `layout.repr.common` |
| `layout.repr.tag` |
| `layout.repr.transparent` |
| `life.rules` |
| `logic.hole.laws` |
| `logic.unfold.lookup` |
| `mach.atomic` |
| `mach.value` |
| `mach.value.size` |
| `mem.containers.release` |
| `mem.layout` |
| `mem.recast` |
| `mem.retype` |
| `mod.std.trusted` |
| `ops.abort` |
| `ops.no-reinterpret` |
| `ops.union` |
| `ptr.tag` |
| `syntax.attr` |
| `syntax.data` |
| `text.str` |
| `transmute.proof` |
| `transmute.try` |
| `transmute.value` |
| `transmute.view` |
| `transmute.view.mut` |
| `transmute.view.try` |
| `transmute.zeroed` |
| `trust.base` |
| `trust.layout` |
| `types.array` |
| `types.class.derive.compiler` |
| `types.class.send` |
| `types.param.perm` |
| `types.ptr` |
| `types.same` |
| `types.slice` |
| `types.static` |
| `types.static.form` |
| `types.struct` |
| `types.target.proofs` |

## Interactions

The call rule, lifetime table and trust inventory state the effects
already specified by RFC 0111. No example, compiler code or Lean
declaration changes in the chapter move.

## Alternatives

Keeping the amendments in chapter 111 makes a reader apply two texts
to decide a single case. Deleting the chapter after moving its rules
breaks links from accepted records.

## Prior art

[Using blocks](../../issues/using-blocks.md) moved from chapter 32 to
the chapters that describe their grammar and behavior.

## Unresolved questions

None about the language. Check that the rule identifiers agree before
and after the move and that the chapter changes pass the PR guard
against the build without any expectation changes.
