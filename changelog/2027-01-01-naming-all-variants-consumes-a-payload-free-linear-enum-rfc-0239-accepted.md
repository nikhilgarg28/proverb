# Naming all variants consumes a payload-free linear enum (RFC 0239, accepted)

2027-01-01

- A by-value match that names every variant in unguarded patterns consumes
  a payload-free `!Discard` enum before the selected arm body runs
  (`values.match.move`). Match on `&x` to keep x available.
- An irrefutable `let` naming the only variant consumes it too.
