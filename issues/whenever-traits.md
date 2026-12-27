# When must a combination of traits supply another implementation?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0173 and implementation of conditional trait obligations
- **Rules:** `gen.whenever.anchor`, `gen.whenever.guard`, `gen.whenever.acyclic`, `gen.whenever.owner`, `gen.whenever.requires`, `gen.whenever.domain`, `gen.whenever.regions`, `gen.whenever.coverage`, `gen.whenever.use`, `syntax.lex.contextual`, `syntax.trait-impl`

## Question

Should [RFC 0173](../design/rfcs/0173-whenever-traits.md) require the
owner of each anchor implementation to supply every conditional
implementation enabled by its guard? For example, should a borrow between
two hashable representations require a checked trace agreement even
before anyone calls a lookup function?

The first version requires explicit use. A generic consumer writes
`Q: Hash, K: BorrowHash<Q>`. Separate bounds on `K` and `Q` do not supply
the law. The obligation remains mandatory even without a consumer.
The alternative of ordinary optional traits allows missing proofs until
a call asks for them. Automatic use and general evidence inversion are
outside this draft.

## Choices for review

See the [open questions and acceptance criteria](../design/rfcs/0173-whenever-traits.md#unresolved-questions).

- **Coverage.** Follow constructed prerequisites when an implementation
  matches without specializing free region parameters. In the
  [open example](../litmus-packages/whenever/pair.open.json), should
  `Pair<T>: P` and `T: Allowed` be retained or split to prove the
  combination impossible? Retaining them can require unnecessary code.
  Further splitting needs a termination argument and a total work bound.
- **Libraries.** Public obligations should be nameable by downstream
  implementations. Decide what visibility to require and whether to
  restrict new obligations and guard implementations or rely on version
  compatibility policy. Adding a guard can break a dependent anchor owner.
  A third crate cannot repair it by supplying the missing provider.
- **Termination.** A provider may need `Q: Mark` for `Key` or `Wrap<T>`
  when `Q` occurs only in a trait argument. Keep RFC 0044 for now.
  Extending RFC 0099's counted search to such plain bounds would need
  a separate design and cost argument. The existing support for bounds
  on associated types already applies to coverage.

## Log

### 2026-12-27, std borrowing laws discussion

The owner requested a draft with `whenever`, an anchor and explicit
generic coverage. Recorded the proposal, its open choices and package
examples for review. No language rule has been accepted by this request.

### 2026-12-27, PR #920 review

The owner chose [explicit use for v1](../design/decisions/explicit-whenever-use.md)
after the [initial review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109735255)
and [follow-up](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109993878).
Revised the draft and examples. Recorded the separate
[method-bound compiler failure](trait-method-where-on-impl-parameter.md).
The RFC as a whole remains open.

### 2026-12-27, PR #920 second review

The [review of 15506aca](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8110861772)
found that refusing every index in a header would stop arrays from
implementing an anchor such as `Borrow`. Narrowed `gen.whenever.domain`
to indices that can narrow a head, and added three examples.
