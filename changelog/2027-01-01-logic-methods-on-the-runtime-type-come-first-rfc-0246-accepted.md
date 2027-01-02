# Logic methods on the runtime type come first (RFC 0246, accepted)

2027-01-01

A plain or final dot receiver can now supply a snapshot when the selected
method requires one. Previously it always supplied the model and could
skip a trait method for the model's method. Ordinary arguments still
require explicit snapshots. Logic methods now spell out the receiver
unless `Self` is known to be logical. Inside a method taking
`self: ModelOf<Self>`, dot syntax searches the model alone. Qualify a
sibling call as `Self::other(self)`.
