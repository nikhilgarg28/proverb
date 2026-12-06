# Replacing a borrowed enum in a failed tag-only guard

- **Kind:** decision
- **Status:** open
- **Blocks:** borrowed matches that replace the scrutinee inside a guard before a later payload binding
- **Rules:** `values.match.modes`, `values.match.assign`, `logic.version`, `logic.match.refine`

```proverb
enum Slot { Full(u32), Empty }
fn replace(slot: &mut Slot) -> u32 {
    match &mut slot {
        Slot::Full(_) if { slot = Slot::Empty; false } => 1,
        Slot::Full(value) => value,
        Slot::Empty => 0,
    }
}
```

The first pattern binds no name. The guard writes the parent and fails.
Tag-only matches already test the captured discriminator after a failed
guard, while the guard's writes persist. Here the next candidate for the
captured discriminator would need to borrow a payload that the current
place no longer contains. Its earlier discriminator proof describes the
value before the write.

One rule rejects writes to the scrutinee from an earlier guard when a
reachable later candidate can bind part of that place. It keeps a single
discriminator read and uses the existing lifetime and overlap checks. The
caller can put the write in a selected arm or start a second match after
the write. This is the recommendation.

Another rule permits the write and retests the affected patterns against
the new value before attempting any later bind. This also needs to define
which candidates see the new tag and which prior failure proofs are still
valid. The compiler may have to read the discriminator again.

## Log

### 2026-12-06

Flat mutable payload guards keep checked writes and a final unbound
fallback can replace the parent. The compiler still rejects this earlier
write when a later candidate binds the payload.
