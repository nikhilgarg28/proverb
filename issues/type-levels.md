# Generic code at types that hold typed memory's records

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, who accepted RFC 0159 in the project thread "Make generic code work with Heap"
- **Blocks:** generic code used at `Heap`, and so containers over any Corp (RFC 0157, paused)
- **Rules:** `logic.level`, `logic.level.param`, `logic.level.arg`, `core.level`, `core.level.check`, `core.kernel.level`

## Question

No function, lemma or trait that is generic over a Corp can be used at `Heap`
([generic-code-at-the-heap](generic-code-at-the-heap.md)). `Heap`'s stakes hold
records, and a record can hold a value of any ordinary type, so it is one level
above them. [RFC 0159](../design/rfcs/0159-type-levels.md) proposes that a
definition is checked once for all levels, as in Lean. The owner asked for this
RFC and a plan on 2026-12-26.

| # | Question | Options | Recommended |
|---|---|---|---|
| Q1 | How does generic code come to work for records? | (a) Definitions with level parameters in the trusted kernel, about 250 lines more. (b) The compiler checks a second copy of what is used with records. (c) Every Corp's stakes are one level up | (a): each body is checked once, and an edit of a body rechecks nobody else. (b) trusts nothing new, costs a whole check for each container used this way, and needs a library's bodies at each use. (c) leaves lists of records and most lemmas out |
| Q2 | Which type parameters take records? | (a) Those of types, and those bounded by `Logical`. (b) Also each function's whose body stores no value of that type. (c) Only those that a program marks | (a): it is read off the declaration, and today's code needs no change but for `pack_record`. It leaves a run-time struct with a record in it, such as `Note { count: u32, seen: Rec }`, without `Option`'s methods, `?`, `Drop` and `Clone`. (b) makes an edit of a body break callers. (c) can be added to (a) later, which would give `Note` those methods |
| Q3 | When does the build start? | (a) After PRs 836 and 840 to 843, which change the same kernel files. (b) When RFC 0157 is taken up again | (a), if containers over any Corp are wanted at all: the kernel is then at rest, and the build also removes the hand-made copies. Nothing else waits for it, so (b) loses nothing but time |

## Log

### 2026-12-26, project thread "Make generic code work with Heap"

A trial kernel with levels accepted all of std with levels put in by the rule of
Q2 (a), and Lean's kernel refused none of the same definitions and proofs. The
kernel ran 4% more instructions for std without levels in it and 7% more with
them. The times could not be told apart. The numbers are in the RFC.

An adversarial review of the draft found no soundness problem. It found that the
rule also has to look at bounds, that two steps of the plan were in the wrong order,
and that the Lean proofs behind `trusted.deeds` are for one level. All three are
corrected.

The owner accepted the RFC (10:31Z): "Sounds good - I accept this but I don't want you
to build it. Please write it up along with any hand off notes on [GitHub] and I will
have Codex pick it up". So each question has its recommended answer (a): levels in the
trusted kernel, the bound `Logical` as the line, and a build after PRs 836 and 840 to 843.
The owner had been told before that this refuses `Option`'s methods, `?` and `Drop` for a
run-time struct with a record in it. The build and its hand-off notes are in
[type-levels-build](type-levels-build.md).
