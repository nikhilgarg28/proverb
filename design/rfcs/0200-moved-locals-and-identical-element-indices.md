# RFC 0200: Moved locals and identical element indices

- **Status:** accepted
- **Issue:** issues/moved-locals-and-identical-element-indices.md
- **Supersedes:** none

## Summary

This RFC records two owner decisions already incorporated in [chapter
3](../../spec/03-values-and-places.md). The decision records explain
[moved local use](../decisions/reject-use-of-a-moved-local.md) and
[identical element indices](../decisions/identical-mutable-element-indices.md).
The RFC supplies the rule and example links for those decisions.

## Rules

| Rule | Examples |
|---|---|
| `values.moved` | `litmus/values-moved/end-moved-local.accept.prvb`, `litmus/values-moved/reuse-moved-local.reject.prvb` |
| `values.exclusive.elements` | `litmus/values-exclusive/two-mut-slice-elements.accept.prvb`, `litmus/values-exclusive/two-mut-slice-same-element.reject.prvb`, `litmus/values-exclusive/two-mut-vec-elements.reject.prvb` |

## Motivation

The two accepted chapter 3 rules need direct links to the decisions and
their examples.

## Design

Keep the accepted chapter 3 text and the existing examples.

## Interactions

The existing assignment, scope cleanup and element separation rules apply.

## Alternatives

The linked decision records describe the choices.

## Prior art

[Chapter 3](../../spec/03-values-and-places.md) already states both rules.

## Unresolved questions

None.
