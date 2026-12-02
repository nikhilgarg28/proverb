# Choices for fungible contracts

- **Kind:** decision
- **Status:** open
- **Blocks:** permission lookup in elaboration (`elab.perm-search`); the capability and threading proposals of pull requests 37 and 39, which rest on calls taking permissions from scope
- **Rules:** `fn.contract.only`, `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `perm.state.choose`, `elab.perm-search`, `mem.trusted`, `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.fixed`, `fn.contract.find`, `fn.contract.find.choice`

## Question

RFC 0003 (`design/rfcs/0003-fungible-contracts.md`) proposes that a
`needs` or `gives` block may hold only types of which any two values that
exist together are the same, that the type a call needs is fixed by what
the call writes, and that the call may then take any permission of that
type from scope. It leaves these to the owner. Each is argued in the RFC.

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | Is there an interface `Fungible`, built on `Logical`, whose law `same` says two values that exist together have one snapshot? | As proposed. Or the stronger property that a type has one value, which puts all state back into indices and reverses `perm.state`. Or another name: `Unique`, `Agree` | As proposed |
| F2 | Must every entry of `needs` and `gives` be `Fungible`? | Yes: any other permission is an ordinary parameter or result. Or only for lookup: another permission may be an entry, and is then always passed with `#` | Yes |
| F3 | May a permission in scope fix a generic parameter (`f` in `cell_ref`, `k` in a function with no reference argument)? | A: never. The type needed is fixed by arguments, written type arguments or a permission passed with `#`, so `cell_ref`, `range_at` and `free` are called with an index written or the permission passed. B: yes, when every permission in scope that fits has one type. C: yes, when exactly one fits, as now | A |
| F4 | Of several candidates of one type, which is taken? | The one with no name that came into scope last, else the named one that came into scope last. Or the last, named or not. Or the first | The first of these |
| F5 | Does elaboration call `same` where a lookup had several candidates, so that the equalities are known facts? | No: the programmer calls `same`, or passes a permission with `#`. Or yes | No |
| F6 | Accepting the RFC retires one decided example, rewrites a call in four and withdraws one rule. Are all approved? | The five examples as the RFC lists them under Rules, and `perm.state.choose` withdrawn with `Budget` passed as a parameter. Or keep them, which means C for F3 and "only for lookup" for F2 | Approve all |
| F7 | Under A, reading a wholly owned cell is `*cell_ref<1>(p)`. Should it need the 1? | Library: `cell_ref` is at fraction 1, as `cell_mut` is, and the read through a fraction has its own name; the first is a checked function over the second. Then the two `static-mut` examples of F6 stay as they are, and `litmus/mem-cell/nested-ownership.accept.prvb`, which reads through two halves, uses the other name. Or language: a generic parameter may declare a default, as `f: Frac = 1`, a new feature that needs its own RFC. Or neither: the 1 is written | Library |

## Least committal choice

None is made. No accepted rule's text is changed, no decided example is
touched and nothing is implemented. The proposed examples are written for
the recommended options; a different choice for F2, F3 or F4 changes them
before the RFC is marked proposed.

## Log

### 2026-12-01, RFC 0003 drafted

Raised with the RFC, at the owner's request for a proposal and a pull
request.

In the conversation that led to it the owner said that `needs` and `gives`
should hold only types that are both logical, so that they erase, and
fungible, so that any value of the type may be passed; agreed that the
interface builds on `Logical`; and preferred the name `Fungible` to
`Agree`, `Unique`, `Singleton` and `Identical`. These are the recommended
options of F1 and F2. They are decided when the owner decides this issue.

The threading review raised the same question as
`permission-interchangeability`, an issue on pull request 39's branch.
This RFC is its third option. Whichever of the two is merged second closes
or links the other.

The examples are package cases under `litmus-packages/` and not files
under `litmus/`, because a new file under `litmus/` changes the recorded
results in `compiler/crates/*/tests/litmus.txt`, which a design pull
request may not change. Pull request 39's `design-litmus-registration`
describes the gap. The cases move to `litmus/` with the build work.

### 2026-12-01, RFC 0003 revised

The first draft recommended B for F3. The owner asked whether that
defeated the point of the proposal, and then asked for A: the type of an
entry is fixed before the scope is read. The RFC, the proposed rules and the
examples now state A, with a new rule `fn.contract.fixed`. A makes four
more decided examples change a call, listed in the RFC, and raises F7.

The owner also asked that `gives` be treated as `needs` is: every entry
`Fungible`, and found at a return without being named. Both were already
proposed (`fn.contract.fungible`, and `fn.contract.find` in place of
"exactly one" in `fn.contract.return`); three examples for `gives` were
added.

### 2026-12-01, the expression question moved out

How an index that is an expression is written as a generic argument was F7
of the revision above. At the owner's request it is tracked on its own, as
[generic-argument-expressions](generic-argument-expressions.md), and does
not block this RFC. F7 is now the owner's next question: whether 1 can be
the fraction `cell_ref` uses when none is written.
