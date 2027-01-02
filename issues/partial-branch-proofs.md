# Naming a shared proof when other branch outputs differ

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `fn.contract.tail.branches`

## Question

Should a branch expression pass on individual proofs that all arriving
arms share when their complete proof lists differ?

In both examples below, each arm gives a positive result. The second
proof equates that result with a different input in each arm.

```rust
fn two(x: u32) -> (r: u32) needs(h: @(x > 0))
    gives(pos: @(r > 0), eq: @(r === x)) { x }

fn partial(c: bool, n: u32, m: u32) -> u32 needs(@(n > 0), @(m > 0)) {
    let y # {pos: z} = if c { two(n) } else { two(m) };
    y
}

fn partial_use(c: bool, n: u32, m: u32) -> u32 needs(@(n > 0), @(m > 0)) {
    let y # {pos: z} = if c { two(n) } else { two(m) };
    prove!(y > 0) by z;
    y
}
```

## Options

1. Keep RFC 0135's whole-list comparison and make the compiler reject
   both bindings. The Lean model follows this rule today.
2. Allow each proof whose proposition agrees on every arriving edge.
   The compiler accepts both programs this way. Each edge can supply
   evidence for `pos`. Neither example could name `eq`. This keeps
   useful evidence available when a function adds another guarantee.

Leave the compiler unchanged pending the owner's decision.

## Log

### 2027-01-02, PR #1347

The [part A review](https://github.com/nikhilgarg28/proverb/pull/1347#issuecomment-8295499638)
confirmed the whole-list reading and asked for a decision on the alternative.
