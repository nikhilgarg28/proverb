# A union of phantom payloads can be Phantom

RFC 0230 allows a union to derive `Phantom` when every payload is phantom.
The positive case now has two variants and exports as
`permission-structs-a-union-declared-phantom.accept`.
The case with a byte payload still fails under `types.class.phantom` and
exports as `permission-structs-a-union-declared-phantom-with-a-runtime-payload.reject`.
