# Which operations may a wrapper use on the result of an input function?

- **Kind:** decision
- **Status:** open
- **Blocks:** selecting a method on a forwarded result in RFC 0016
- **Rules:** `macro.template.opaque`, `macro.use.function`, `macro.use.expansion`

## Question

The [copied-signature question](macro-refresh.md#result-types-in-a-copied-signature)
also applies to method lookup. A generator accepts an arbitrary `Fn`. When it copies the signature, can
it call `$f($(f.arguments)).wrapping_add(1u32)`? The target might return
a `u32`, a record with a different method, or a value with no such method.
The generator has no bound promising any of these.

One choice is to check operations on this result against the actual
signature at each use. This permits the wrapper on a `u32` function,
rejects incompatible targets and needs an explicit exception to typing
all template expressions where written. Definition-site names would
still keep their bindings.

The other choice is to keep the result abstract, checking the wrapper
once. A wrapper can store a result, log and return it, but needs a
declared bound or a concrete signature for type-specific operations.

## Log

### 2027-01-01, PR #1281

The second review asks for method calls on forwarded results. After
the resolver admitted ordinary method syntax, the template checker
reported P0203 on the abstract result before any target was supplied.
