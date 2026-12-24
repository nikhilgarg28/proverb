# When is a recursive generic call at a larger type allowed?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0124; iterator adapters with a `fold` of their own
- **Rules:** `gen.recursion`

`gen.recursion` rejects every program in which a generic function might reach itself
at a larger type (decision G4 of [core-generics-choices](core-generics-choices.md)).
The owner chose on 2026-12-24 to write the standard library's iterator adapters as
Rust does ([decision](../design/decisions/adapters-fold-as-in-rust.md)). The rule
rejects them although their calls end.
[RFC 0124](../design/rfcs/0124-growing-generic-calls.md) proposes to relax it.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | How to tell that growing calls end | follow them with the types the program uses; allow growth where the receiver shrinks, judged by form; keep today's rule and hide the closure's type in a trait value | **Follow them**, and only them: programs that today's rule accepts cost nothing more. A rule on form still rejects an iterator whose own `fold` builds another chain. |
| D2 | The limits | 128 repeating growing calls and a type size of 65,536; others | **128 and 65,536.** Rust's limit is 128 instances of one function on a path. An iterator chain needs one call for each adapter. The size stops types that double before they fill the memory. |
| D3 | May a package raise the limits | no; an attribute, as Rust's `recursion_limit` | **No.** The same package is then accepted everywhere. Add it when a real program needs it. |
| D4 | Is a function followed that the program doesn't use | yes, with its type parameters left open; no, as Rust | **Yes.** Its author sees the error, as today. Only a call that depends on the caller's types waits for its use. |
| D5 | Is the number of instances limited as well | no; yes | **No.** A limit would reject very large ordinary programs. The cost: a contrived program with two repeating calls at each of 100 levels is rejected at once today, and its check would no longer finish. |

## Log

### 2026-12-24, drafted and reviewed

The first draft followed the instances of every program and limited the depth of
types. An independent review found an endless program that no limit stopped in time (a
binary counter in types), a program with two instances that was rejected, and
programs without recursion whose check became very slow. The rule was changed: today's
rule stays as a first test, the limit counts growing calls, and a call that depends
on an open type waits for its use. Each of the review's programs that the compiler
supports now has the outcome that the RFC states.
