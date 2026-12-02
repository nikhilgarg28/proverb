# Choices for fungible contracts

- **Kind:** decision
- **Status:** open
- **Blocks:** permission lookup in elaboration (`elab.perm-search`); the capability and threading proposals of pull requests 37 and 39, which rest on calls taking permissions from scope
- **Rules:** `fn.contract.only`, `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `perm.state.choose`, `elab.perm-search`, `mem.trusted`, `ops.using`, `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.determined`, `fn.contract.find`, `fn.contract.find.choice`

## Question

RFC 0003 (`design/rfcs/0003-fungible-contracts.md`) proposes that a
`needs` or `gives` block may hold only types of which any two values that
exist together are the same, that the type of each entry is determined by
the function's ordinary parameters and results, and that a call may then
take any permission of that type from scope. It leaves these to the owner. Each is argued in the RFC.

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | Is there an interface `Fungible`, built on `Logical`, whose law `same` says two values that exist together have one snapshot? | As proposed. Or the stronger property that a type has one value, which puts all state back into indices and reverses `perm.state`. Or another name: `Unique`, `Agree` | As proposed |
| F2 | Must every entry of `needs` and `gives` be `Fungible`? | Yes: any other permission is an ordinary parameter or result. Or only for lookup: another permission may be an entry, and is then always passed with `#` | Yes |
| F3 | What may fix the type of a `needs` or `gives` entry? | D: the signature alone. Every generic parameter in an entry's type occurs in the type of an ordinary parameter, or for `gives` of a result; a declaration that fails is rejected, and the entry or the parameter becomes an ordinary parameter or result. A: a call may also write the parameter or pass the permission with `#`. B: a permission in scope may fix it when every one that fits has one type. C: when exactly one fits, as now | D |
| F4 | Of several candidates of one type, which is taken? | The one with no name that came into scope last, else the named one that came into scope last. Or the last, named or not. Or the first | The first of these |
| F5 | Does elaboration call `same` where a lookup had several candidates, so that the equalities are known facts? | No: the programmer calls `same`, or passes a permission with `#`. Or yes | No |
| F6 | Accepting the RFC retires one decided example, rewrites a declaration or a call in seven and withdraws one rule. Are all approved? | The eight examples as the RFC lists them under Rules, and `perm.state.choose` withdrawn with `Budget` passed as a parameter. Or keep them, which means C for F3 and "only for lookup" for F2 | Approve all |
| F7 | Under D the memory primitives that leave an index to the permission found are rejected as written. Which repair does each take? | `cell_ref(p, f)` and `free(p, n)` take the index, which keeps lookup, and the range primitives take the permission, `range_at(p, i, &r)`, one argument where the indices are three. Or every primitive takes the index. Or every primitive takes the permission | The first |
| F8 | A type parameter that no ordinary parameter mentions is fixed by a written type argument, as in `size_of<T>()`. May it occur in an entry's type? | No: the rule has no exception, and allowing it later breaks nothing. Or yes: a type parameter is exempt, the entry's type then following from the instance and the arguments | No, for now |
| F9 | May an entry's type mention the state of an earlier entry, as a range whose bound is a field of one? | Yes, with entries taken in order; the earlier entry's state is the same whichever permission is taken. Or no. The proposed text says neither | Yes |

## Least committal choice

None is made. No accepted rule's text is changed, no decided example is
touched and nothing is implemented. The proposed examples are written for
the recommended options; a different choice for F2, F3, F4 or F7 changes
them before the RFC is marked proposed.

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

### 2026-12-01, the full fraction is written

The owner decided what was F7: a read of a wholly owned cell writes its
fraction, `*cell_ref<1>(p)`, and the library is not changed for it. An
example with a written 1 was added. Defaults for generic parameters, which
would spare the 1, are to come later and are tracked as
[generic-parameter-defaults](generic-parameter-defaults.md). The owner
asked that both that and the expression question stay out of RFC 0003. F1
to F6 remain.

### 2026-12-01, the type of an entry is read from the signature

The owner proposed a stronger form of F3: the type of an entry should be
derivable from the function's signature without looking at a call, so a
`needs` or `gives` entry whose type the ordinary parameters and results do
not determine is disallowed, and what is not determined moves into the
ordinary inputs and outputs. The owner asked for the pull request to be
brought up to that discussion. The RFC, the proposed rules and the
examples now state it as D: `fn.contract.determined` replaces
`fn.contract.fixed`, and no example writes a generic argument, so the
written 1 of the entry above is now an ordinary argument, `cell_ref(p,
1)`.

D rejects the declarations of `cell_ref`, the range primitives, `free` and
`Scope::exit` as they stand, and changes eight decided examples where A
changed five. It raises F7, F8 and F9, which the owner has not answered;
the examples follow the recommended option of each.
