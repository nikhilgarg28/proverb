# Proofs do not know which values may be lost

- **Kind:** design
- **Status:** open
- **Blocks:** nothing
- **Rules:** `mach.model`, `corp.trait`, `corp.owns`, `ptr.borrow`

## What is missing

`foundation::typed::copyable<T>()` says whether a value of `T` holds nothing
linear and no Share, so that it may be overwritten or lost where it is stored
(`mach.model`). To a proof it is only a name: neither `copyable<u32>() === true`
nor `copyable<Vec<u8>>() === false` has a proof.

So a Corp can't use what the rules allow for a `u32`:

- A store over a value needs the old record to be copyable. No Corp can prove
  that of a value it has stored, so no cell can be overwritten without first
  taking the old value out.
- A store asks for `alone` unless the value is copyable (`corp.owns`). So every
  store proves `alone`.

The obvious step is a lemma, `copyable<T>() === true` for `T: Copy`.

## Why the lemma alone is not safe

It would let two claims write the same cell while a borrow is open. This was
found by reading, not by running a program.

Say a Corp has one cell with a `u32` and two claims. The first knows that the
cell holds 0, and may write any value, after which it knows nothing. The second
may only store 0, at any time and without reading. Both rights hold for every
rest, so the first claim's right holds beside the second one:

```proverb-loose
let e: &mut u32 = borrow_mut(p, &mut first, 0, ..);
*e = 5;
store_at(p, 0, &mut second);    // allowed: the books accept a 0 either way
assert!(*e == 5);               // proved, and false
```

`ptr.borrow` gives a `&mut T` if the claim may write every value. It counts on
no other claim being able to write there meanwhile, but it doesn't ask for it.
Today that can't go wrong, only because the second claim's store has no proof:
it would have to show that the value it writes over is copyable.

## Directions

- **A borrow asks that its claim is alone** (recommended). `borrow_mut` needs
  `alone(x, l)` of `corp.owns` for every type, not only for a value that may not
  be lost. A `FULL` grant is alone, so std doesn't change. Then the lemma can
  come.
- **No lemma.** Then a shared cell of a `u32` can't be written in Proverb, and
  needs a trusted type.

## Log

### 2026-12-24, project thread "Build arenas in std"
Found in the review of RFC 0118.
