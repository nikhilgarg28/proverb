# When do generic calls go on without end?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0124; iterator adapters with a `fold` of their own
- **Rules:** `gen.recursion`

`gen.recursion` rejects by form each program in which a generic function might reach
itself at a larger type (decision G4 of
[core-generics-choices](core-generics-choices.md)). The owner chose on 2026-12-24 to
write the standard library's iterator adapters as Rust does, and that rule rejects
them although their calls end. [RFC 0124](../design/rfcs/0124-generic-instances-are-followed.md)
proposes a more exact rule.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | How to tell that calls end | follow the instances up to a limit; keep a rule on form that allows growth where the receiver shrinks; keep today's rule and hide the closure's type in a trait value | **Follow them.** It accepts every program whose calls end within the limits, and the trial takes less time than today's check on small programs. A rule on form still rejects an iterator whose own `fold` builds another chain. |
| D2 | The limits | 128 deep and 65,536 parts; others | **128 and 65,536.** 128 is Rust's default for its own limit and that of RFC 0099. A chain of 50 adapters is 58 deep. The second number stops types that double at each step before they fill the memory. |
| D3 | May a package raise the limits | no; an attribute, as Rust's `recursion_limit` | **No.** The same package is then accepted everywhere. Add it when a real program needs it. |
| D4 | Is a function followed that the program doesn't use | yes, from its own type parameters; no, as Rust | **Yes.** Its author then sees the error, as today. |
| D5 | Is the number of instances limited as well | no; yes | **No.** A limit would reject very large ordinary programs. The cost is that a small program made to need 2^100 instances is not rejected, and its check doesn't finish in any useful time. |

## Log

### 2026-12-24, drafted

RFC 0124 drafted. A trial in the compiler gives the outcomes of its examples, except
for computed const arguments, which the compiler doesn't support yet.
