# Accessor release proofs (RFC 0102)

2026-12-21

An explicit proof closure at an accessor return can bind the future
snapshots left by the borrower. The slice library uses these proofs to
derive its read guarantees from the logical list operations. For raw
writes, pass the list proofs explicitly or use a checked accessor.
