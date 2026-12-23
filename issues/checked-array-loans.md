# Project a slice loan to an array of proved length

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on 2026-12-22, design/decisions/explicit-array-accessors.md
- **Blocks:** returning a borrowed array from a slice, including Rust-style fixed-size chunks
- **Rules:** `types.slice`, `core.ctx.unsized`, `core.check.element`, `elab.element`

## Question

How does a programmer request an array place of type `[T; N]` backed by
a borrowed slice whose length is proved equal to N?

1. Provide explicit `as_array` and `as_mut_array` accessors that lower to
   a checked place projection. This keeps ordinary range typing unchanged
   and gives a distinct site for diagnosing a missing length proof.
2. Insert the same projection when an array loan is expected. This also
   requires specifying when the expected type directs inference and
   whether the conversion participates in trait selection.
3. Keep the representation as a slice and use a logical width. This
   handles indexed access but cannot satisfy an array parameter.

## Proposed checks for either array-place option

For a source slice with snapshot list xs, check a proof of
`length(xs) === N` in the current context. Form the array snapshot from
that same list and proof. Retain the original parent and path for
separation. Projected element i is the same place as source element i.
Restoring a mutable array replaces the list of the held slice. Its length
still equals N. For a subrange, the enclosing range loan restores the
parent by splice. A zero-length projection needs no element address to be
read. No new trusted function is required by this rule.

The C representation must support a loan into the middle of existing
element storage. An arbitrary subrange has no enclosing C array wrapper
object. A cast to a wrapper pointer cannot establish that one exists.
Check whole-array loads and stores as well as element access in all three
backends. A temporary copy would lose the place's identity.

## Log

### 2026-12-21

The library checks whole and ranged widths using `as_fixed`,
`as_fixed_mut`, `fixed_view` and `fixed_view_mut`. The logical width
is erased. Returning the input slice as `&[T; N]` gives P0200. Calling a
free function with an explicit const parameter also gives P0300 in
typed output. The existing Core range rule constructs a slice snapshot
with a fits proof. Rust and Lean would both need to check the equality
proof at a new array projection.

### 2026-12-22, slice and array implementation thread

The owner selected option 1, explicit `as_array` and `as_mut_array`
accessors. The caller proves exact length. The returned place uses the
same storage. Ordinary range typing is unchanged. RFC 0103 describes
the proposed Core representation and its checks.
