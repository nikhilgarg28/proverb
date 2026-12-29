# RFC 0200: Moved locals and identical element indices

- **Status:** accepted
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
