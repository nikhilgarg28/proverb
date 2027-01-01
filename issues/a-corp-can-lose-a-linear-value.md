# A program can lose a linear value through a Corp it writes itself

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the build of RFC 0118 (PR #723)
- **Blocks:** nothing
- **Rules:** `corp.trait`, `corp.owns`, `core.sound.statement`

## What is accepted

A program of about 670 lines with no trusted code defines

```proverb-loose
fn forget<V: ?Discard>(v: V) needs(&Globals, &Abort)
```

which takes any linear value and never destroys it or hands it on. `main`
calls it on a `Box` whose contents must be ended with a function of their own,
and returns normally.

It writes a Corp, `Sink`, whose books say little: the block of each token that
is claimed is live. They do not say that a value stored in the block is
claimed. Then:

1. `forget` adopts a static block into `Sink`. It gets the claim to the block's
   token, and the linear `Born` that a release of the block takes.
2. It stores `{ v, born }` in the block. The store trades the claim to the
   token for a claim to nothing, which `Sink`'s books allow.
3. It joins the claim to nothing to the claim to a second block and releases
   that block.

Nothing linear is left in the program, and `v` lies in a block that nothing
can reach.

These are the parts that matter, shortened. The rest of the program proves the
laws of `Corp` for `Sink`, and it is the same kind of proof as for the Heap.

```proverb-loose
// What a claim says about each block: nothing, or that it is ours.
enum Part { Nothing, Tok(size: Nat, align: Nat), Bad }

impl Corp for Sink {
    type Stake = Pt;    // a `Part` for each block

    // A claimed block is live and holds no value. Of a block that nobody
    // claims they say nothing, and that is the gap.
    logic fn books(v: View, x: Pt) -> Prop {
        forall |i: Nat| match (x.at)(i) {
            Part::Nothing => true,
            Part::Tok(n, al) => live(v, i, n, al) && holds_no_value(v, i),
            Part::Bad => false,
        }
    }
    // ...the laws
}

fn forget<V: ?Discard>(v: V) needs(&Globals, &Abort) {
    let (a, first, f) = GRAVE.acquire()?;
    let (b, second, g) = SPARE.acquire()?;

    // 1. A block for `v`: the claim to it, and the `Born` that a release takes.
    let (born, claim) = corp::adopt<Pt, Sink>(a, f);

    // 2. Both linear values go into the block. The claim that comes back is
    //    the empty one, which these books allow.
    let nothing = store_at(first, Buried { v, born }, claim);

    // 3. A claim is linear, so the empty one has to go too: into the claim to
    //    a second block, which is then given back.
    let (born2, claim2) = corp::adopt<Pt, Sink>(b, g);
    SPARE.release(second, corp::release(born2, Holding::join(claim2, nothing)));
}
```

## Why it should not be

Decision C3 of
[soundness-of-permission-free-linear-types](soundness-of-permission-free-linear-types.md)
puts linear values into the soundness guarantee: on normal exit each has been
consumed or handed on. A type whose safety rests on its value being used up,
such as a guard of a running task, would be unsound. No such type is known in
std today, and the program reads and writes no memory it may not.

[RFC 0116](../design/rfcs/0116-books-account-for-every-claim.md) closes the
same hole for the Heap, whose books claim every stored value. It leaves the
choice to each Corp, so it does not close this one.

## Which rule could refuse it

Step 2 is the only step to refuse. Adopting a block, joining claims and giving
an empty block back are all fine by themselves. Step 2 is allowed today because
`stores` of `foundation::corp` asks one thing of a store: that the books hold
afterwards with the claim that comes back. So there are two places for a rule:
what `corp.trait` asks of the books, and what a store asks of that claim.

A law on the books alone is not enough. Take "books with no claim out hold no
value that may not be lost". It refuses the program above, but not one that
puts the claim to the second block into `Buried` as well: the books then still
have a claim out, the one that lies inside the block.

## Directions

- **A Corp says who owns each stored value** (the owner chose this;
  [RFC 0118](../design/rfcs/0118-a-corp-says-who-owns-each-value.md) has the
  final form). `Corp` gets one more member and three laws, and a store one more
  condition. As first proposed:

  ```proverb-loose
  // Does the claim `x` own what is stored at `l`?
  logic fn owns(x: Self::Stake, l: Loc) -> bool;

  // 1. Where the books hold a value that may not be lost, a claim owns it.
  // 2. A joined claim owns what its two parts own.
  // 3. Two claims that are valid together never own the same place.
  ```

  A store of a value that may not be lost at `l` then needs the claim that
  comes back to own `l`. The writer holds that claim, so it is not inside the
  value, and `v` can be reached from it. In `Sink`, law 1 has no proof: its
  books allow a value that nobody claims. A Corp whose stored values may all be
  lost writes `false` and has nothing to prove. This has to be proved in the
  Lean model first, for any number of Corps whose cells hold each other's
  claims.
- **Let only std write a Corp.** `Corp` becomes a trait that no other package
  may implement. It is a small change and can be lifted later. Until then no
  other library can keep books for its own memory. Arenas do not need that:
  their cells are the Heap's.
- **Accept it, and say so.** C3 would have to be weakened, and no safety
  argument could rest on a linear value being used up.

## Log

### 2026-12-24, project thread "Build arenas in std"
Found by the adversarial review of RFC 0116. The program was checked and run
with the compiler of the build that goes with that RFC: it returns 42. A
version that drops the value instead is refused with P0311.

### 2026-12-24, project thread "Build arenas in std"
Added the shortened program, the step that a rule has to refuse, and what the
first direction would add to `Corp`. None of the three is built or proved.

### 2026-12-24, project thread "Build arenas in std"
The owner chose the first direction (card, 05:31Z). Its third law is false for
the Heap, which lends a cell in two halves, so two claims can own a part of
the same place. RFC 0118 has laws that hold: a claim to nothing owns nothing,
a joined claim owns what its parts own, and a value that may not be lost is
owned by a claim that is out. A store then asks that no other claim owns a part
of the place. The Lean model proves that this is enough, for any number of
Corps, and the Heap proves the laws in a prototype of std. The program above is
refused there: `Sink` has no proof of the last law.

### 2026-12-24, project thread "Build arenas in std"
A separate session reviewed the RFC and found no way left to lose a value in
safe code. Its findings changed the text: which values count, what no Corp can
do any more, and what the model does and does not cover. The model now has the
adopting and releasing of a block, which the program above starts with.

### 2026-12-25, project thread "Build arenas in std"
RFC 0118 is built. A Corp states `owns` and proves its three laws, and a store
or write of a value that may not be lost asks that no other claim owns a part of
the place. `litmus/machine/corp-value-unowned.reject.prvb` has a Corp that says
no claim owns anything, as `Sink` would have to, and its last law is refused. A
full Corp that keeps such a value runs in `testkit/tests/source-runs/own-corp.prvb`.
