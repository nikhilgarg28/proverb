# When is a recursive generic call at a larger type allowed?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, accepting RFC 0124
- **Blocks:** nothing
- **Rules:** `gen.recursion`

`gen.recursion` rejects every program in which a generic function might reach itself
at a larger type (decision G4 of [core-generics-choices](core-generics-choices.md)).
The owner chose on 2026-12-24 to write the standard library's iterator adapters as
Rust does ([decision](../design/decisions/adapters-fold-as-in-rust.md)). The rule
rejects them although their calls end.
[RFC 0124](../design/rfcs/0124-growing-generic-calls.md) proposes to relax it.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | How to tell that the calls end | limit how deep the types that the program needs may nest; allow growth where the receiver shrinks, judged by form; keep today's rule | **Limit the types.** It is one sentence, accepts every example program in the repository, and the check takes less time than today's. A rule on form still rejects an iterator whose own `fold` builds another chain. |
| D2 | The limit | 128; another number | **128**, as for the search for implementations (RFC 0099). An iterator chain needs one level for each adapter. |
| D3 | May a package raise the limit | no; an attribute, as Rust's `recursion_limit` | **No.** The same package is then accepted everywhere. Add it when a real program needs it. |
| D4 | Is a function checked that the program doesn't use | yes, with its type parameters left open; no, as Rust | **Yes.** Its author sees the error, as today. Only a call that depends on the caller's types waits for its use. |
| D5 | What happens with a program that needs more than a million instances of one function | the compiler may give up with an error; it runs on | **It may give up.** The number is a limit of the compiler and not of the language, so it can change. |

## Log

### 2026-12-24, drafted and reviewed twice

The first draft limited the depth of types too. It treated `S::Next` of an open type
as larger than `S`, so it rejected a program with two instances, and it followed the
instances of every program, which was slow for some.

The second draft counted the calls that grow a type. An independent review found
programs whose outcome depended on code that they never use, endless programs that the
text accepted, and an 8-line endless program that filled the memory.

The third draft goes back to the depth of types. An associated type of an open type
nests 1 deep, only functions whose types might get too deep are followed, and equal
parts of types are shared. Each program of both reviews that the compiler supports has
the outcome that the RFC states.

### 2026-12-24, third review

The third review confirmed the rule and found gaps in its text: const arguments that
are computed, associated types that a bound names, default methods with a bound on
`Self`, implementations for all types, methods with type parameters behind a trait
value, and types in declarations. The rule now covers each of them. The review also
found an endless program that the trial's estimate missed
(`type-by-trait-argument-grows`).

### 2026-12-24, check of the revised text

A fourth independent review looked at the text alone. It found that the rule didn't say
when two unknown types are the same, which left `next-type-by-trait` without a clear
outcome. It also found that calls through trait values could hide endless instances,
that "the `drop` of each type" had two readings, and that the exclusion of computed const
arguments was only in the RFC. The rule now says all of this. The estimate was wrong for
three more programs, so the trial follows every instance instead, which takes as long.

No review has looked at the text since. The parts on trait values, const parameters and
bounds on `Self` can't be tried yet, because the compiler can't build such programs.

### 2026-12-24, accepted

The owner accepted the RFC with a limit of 128 that no package can raise (D1 to D3). D4
and D5 follow the recommendations, which the text states. The build is next.
