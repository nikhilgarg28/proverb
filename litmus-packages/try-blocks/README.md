# Try-block cases

These virtual single-package trees belong to accepted RFC 0002 and to
RFC 0098, which replaces its `view` with `took` and `made`. The driver suite
checks each as a package (`try_block_packages_reach_their_decided_verdicts`):
an accepted case checks, and a rejected one stops with its expected text in
the first error. The two cases over a `using` block of a user's own scope,
`inner-using-cleanup.accept.json` and `outer-using-remains.reject.json`, are
paper cases until the compiler supports such scopes.

Each custom-carrier case includes its implementation of `std::ops::Try`. The
law rejections change one mapping in that implementation; all user types
still undergo ordinary ownership and contract checks. Cases use integer or
unit payloads or explicit Ticket values to avoid relying on container
cleanup.
