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
| `q5_loop` | A loop calls the method on each pass. The fact that the origin is unchanged is kept by the loop | accepted |
| `q5_loop_value` | The same, and the value after the loop follows from what the loop keeps | accepted |
| `q5_loop_nopromise`, `q5_loop_redirect`, `q5_loop_wrongvalue` | Without the promise, with a method that replaces the reference, and with a wrong value | refused |
| `w1_walk` | A walk along a list sets each element to 0. Each pass goes on with a reference of a new origin. The sum of the final list is known to be 0 | accepted |
| `w1_wronghead`, `w1_wrongclaim` | The same but it writes 1, and with a wrong sum claimed | refused |

In the loops the program states the kept fact about the origin. The compiler
would have to add it.

In the walk, `Chain<b, c, done>` says how the end of the borrow `c` gives the end
of the first borrow `b`: the elements in `done` go back in front, in reverse. The
loop keeps one such value, and each pass makes the next. The list is stood in for
by `Hand`, and splitting it into head and tail is trusted. A trusted function is
called for each of the two variants, and nothing checks that the list has that
variant. So the trial shows that the facts fit together through a loop. It
doesn't show that the rules are sound. The program states the chain and the lemma
about sums. A `return` of the result from inside the loop stops at P0907, a bug
in the trial compiler, so the loop ends first.

So one equation in a contract, `final!(self).o === self.o`, closes the gap for
methods. Its source form is not decided.
