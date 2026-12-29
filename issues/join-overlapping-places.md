# Overlapping place binders in handwritten Core

- **Kind:** decision
- **Status:** open
- **Blocks:** formation of arbitrary Core join and loop signatures
- **Rules:** `core.check.join`, `core.check.loop`, `elab.join`

## Question

Must a Core signature reject two entries for the same place, or one for a
place and another for its field? Consider a whole record `p` with an
ordinary field `x`. All logical names below are distinct.

```text
join J[p -> v, p.x -> w]() = s1 in s2
join K[p.x -> v, p.x -> w]() = s1 in s2
```

[Chapter 13](../spec/13-core.md#checking-statements) assigns the current
contents to each name at a jump. In the continuation it gives each listed
place its variable. The jumps make the two contents related, but the text
does not describe a relation between the fresh names available in the
continuation. A first matching entry would give `v.x` for a read of `p.x`
in `J`, and `w` with the entries reversed. In `K` both variables name the
same place. The same question applies to a loop head or exit separately.

## Options

1. Require pairwise disjoint places in each signature. This matches the
   lists generated under [chapter 14](../spec/14-elaboration.md) and
   [RFC 0125](../design/rfcs/0125-joins-list-written-fields.md).
2. Accept overlap and define the additional names by projection from
   the outermost entry, with an explicit convention for duplicates.
   Parameter types mentioning either name then need that substitution.

The first option imposes no extra work on source elaboration. The second
makes additional handwritten Core programs meaningful.

## Log

### 2026-12-29, PRs #933 and #951

[JoinSeparation](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/JoinSeparation.lean)
checks disjointness, exhibits the order dependence of the candidate
lookup, and proves disjointness for source lists in unique declaration
order. The Core continuation proofs assume this premise. The witness
makes no claim about acceptance by either executable checker.
