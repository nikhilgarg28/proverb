# Final values with several borrows and methods

Hand trials for RFC 0227. They need `std/lifetime` as on `main` at the time,
with `std-lifetime-api.diff` applied. Everything the compiler would do at a
borrow, at its end and at a split is written out as a call of a trusted
function, so these programs show that the rules are enough for the proofs. They
do not show that the rules are sound. Checked with `proverb check`, not run.

Each borrow has an origin. `begin` makes it where the place is lent,
`done_of` gives `LastOf<origin, v>` where the reference is given up, `left` gives
`LeftOf<origin, w>` where the owner has the place back, and `agree` proves
`v === w` for equal origins.

| Program | Shows | Result |
|---|---|---|
| `q1_two` | Two borrows at once, both final values known | accepted |
| `q1_wrongvalue` | The two values exchanged | refused |
| `q1_crossed` | The two origins exchanged | refused |
| `q2_writer_fn` | A method called twice writes through a stored reference. The origin is an argument of the struct's type | accepted |
| `q2_writer` | The same without a helper function | refused, should pass: proof search misses the last step |
| `q3_same` | The origin is in the value, and the method promises that it is unchanged | accepted |
| `q3_nosame` | The same without that promise | refused |
| `q3_redirect_ok` | A method that puts another reference in its place, and promises nothing | accepted |
| `q3_redirect_claims` | The same with the promise | refused |
| `q4_go` | A function returns a part, and the final value of the whole follows from it | accepted |
| `q4_go_wrong`, `q4_go_wrong2` | A wrong value for the part, and for the rest | refused |
| `q4_part` | `q4_go` with its caller | stops at P0300, a missing compiler feature |

So one equation in a contract, `final!(self).o === self.o`, closes the gap for
methods. Its source form is not decided.
