# Types that contain each other (RFC 0127, accepted, not on main yet)

2026-12-26

- Structs, enums and unions may contain each other, and facts about their values work as for a type that
  contains itself (`types.group.snapshot`). Logical types may too (`types.group.logical`), which was the error P0239.
- Logic fns may call each other when each has `#[decreases(e)]` and each call has a smaller measure
  (`logic.fn.total.group`). It was the error P0326.
- `litmus/types-logical/recursive-mutual`, where `Even` and `Odd` hold each other, is accepted now.
