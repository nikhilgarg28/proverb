# An equation of models is not proved from itself for some types

- **Kind:** task
- **Status:** open
- **Rules:** `logic.hole`, `types.logical.model.replace`

Where a tuple, or an array inside an enum, contains a type with its own
model, a hole does not prove `a === b` from the fact `a === b`:

```proverb-loose
struct Counter { count: u32, cache: u32 }
impl Model for Counter {
    type M = Snap<u32>;
    logic fn model(s: Snap<Self>) -> Snap<u32> { s.count }
}

fn tuple(a: &(u32, Counter), b: &(u32, Counter))
    needs(@(a === b))
{
    prove!(a === b);        // P0312
}
```

`Option<[Counter; 3]>` fails the same way. `Option<Counter>`, `[Counter]` and
a generic struct at `Counter` work. A struct that is not generic and has a
`Counter` field stops at P0300.

The tuple's model is probably built as Core's structural `model` term, which
does not know `Counter`'s model function; `Types::needs_conversion` in
`from_typed/logic.rs` does not look into tuples and arrays.

## Log

### 2026-12-23, found

The review of RFC 0110 found it, on `main` as well as on that RFC's trial.
