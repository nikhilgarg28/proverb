# Should an if join establish a conditional snapshot fact?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Only common facts survive an if join](../design/decisions/if-joins-keep-common-facts.md)
- **Blocks:** conditional snapshot facts in the shared model and compiler
- **Rules:** `elab.join`, `logic.facts.exits`

## Question

Should a merge after an `if` establish an equality between a written
place's new snapshot and a conditional expression of the two arriving
snapshots?

`elab.join.value` explicitly asks for that equality. The
[facts at every exit decision](../design/decisions/facts-every-exit-has-are-known-after.md)
and `logic.facts.exits` retain only propositions each arriving path
already has. The whole conditional equation was never in either branch's
scope in these examples. Each program is independent.

```proverb
fn f(c: bool, y: u32, z: u32, x: &mut u32) {
    if c { x = y; } else { x = z; }
    prove!(x === if c { y } else { z });
}
```

```proverb
fn f(c: bool, y: u32, z: u32) {
    let x = if c { y } else { z };
    prove!(x === if c { y } else { z });
}
```

- Treat the equality as a special fact the join derives. Specify that it
  is in addition to the facts preserved under `logic.facts.exits`.
  The compiler and model would need the conditional term and proofs at
  both jumps.
- Limit the join to the common facts. Remove `elab.join.value` and keep
  listing the written places and assigning their new snapshots. A
  conditional equality would need separate proof evidence.

The second reading matches the compiler and the later decision as
written. The first gives programs a proof they cannot get from the
current compiler. Until decided, keep the shared model's named gap
and keep its ordinary join checks.

## Log

### 2026-12-29, PR #1004

[The milestone 3 review](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8202316848)
found P0312 on both examples on main at `65370546`. A reflexivity
control using the same conditional term on both sides is accepted.
The compiler's Core for `swap_one_arm` lists the array with an empty
proof parameter list. This leaves the shared model's conditional
join proposal on hold pending the owner's decision.


### 2026-12-29, PR #951

The owner [dropped the conditional join fact](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8202626637).
Only the facts shared by all arriving paths survive. To carry a
conditional equality, each branch can return a value and its proof.
