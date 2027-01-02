# An incremental build rejects a library that a clean build accepts

- **Kind:** task
- **Status:** open
- **Rules:** `core.check.evidence`

## Goal

A build with an earlier build's `target` folder gives the same answer as a clean
one. In one case it doesn't. The package is all that the Rust bridge prints for
chrono. It was built once, then the library gained two implementations of
`std::iter::Iterator` and an import of `std::logical::ModelOf`. The second build
with the same `target` ends with P0907 in `LocalResult::map`, which did not
change: "the evidence for a type argument's bound does not prove it". After
`target` is deleted the same source builds, six times of six.

Two small packages with the same change don't show it. So a remembered result
probably depends on the list of implementations without saying so, and the size of
the library matters.

## Verification

The two versions of the library, built one after the other, give what a clean
build of the second one gives. A test holds the smallest pair that shows the bug.

## Log

- 2027-01-01: found while the bridge learned to print `for` loops over Rust's
  iterators. The cause isn't known.
