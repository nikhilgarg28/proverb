# Express exclusive scope entry in the hook receiver

- **Kind:** decision
- **Status:** open
- **Blocks:** generic dispatch of mutable lending in RFC 0015
- **Rules:** `ops.using.storage`, `life.lend`, `core.check.enter`

## Question

A generic function with `S: Scope` and `s: &S` sees `enter(&self)` and
`exit(&self)`. A mutable lending descriptor needs an exclusive parent
hold of its referent throughout the body. Current Core has a private
shared view backed by an exclusive hold, with checks specific to the
mutable lending binding. If generic `using` accepted a shared alias of
that descriptor just because it implements `Scope`, the source signature
would omit the exclusive obligation.

- **An exclusive scope trait.** Use `Scope` for shared hooks and add an
  exclusive counterpart, provisionally `ScopeMut`, whose hooks take
  `&mut self`. Both use the same pinned-token and authority rules.
  A `LendingMut` descriptor implements the exclusive protocol, and a
  generic caller declares that bound and supplies an exclusive place.
  If the same type implements both protocols, specify how the using head
  selects one. The `mut` on an inside binding cannot make that choice.
- **An associated receiver mode on `Scope`.** Keep a single trait, but
  give its hook receiver a statically declared shared or exclusive mode.
  This requires specifying how the type checker abstracts over a borrow
  mode or constrains it when a generic caller supplies a place.

## An associated borrow mode

One proposal is a closed compile-time kind with the two existing borrow
modes, shared and exclusive. A mode annotates a place parameter or
receiver. It does not turn a borrow into a first-class value. The spelling
below is schematic.

```proverb
trait Scope {
    mode Receiver: BorrowMode;
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    // Key, Inside and Token as in RFC 0015.

    fn enter(borrow<Self::Receiver> self) -> (k: Key, x: Inside<k>)
        needs(&Needs, &mut NeedsMut) gives(Token<k>);
    fn exit<k: Key>(borrow<Self::Receiver> self)
        needs(&Needs, &mut NeedsMut, Token<k>);
}

fn run<S: Scope>(s: borrow<S::Receiver> S)
    needs(&S::Needs, &mut S::NeedsMut)
{
    using s;
}
```

One implementation chooses `Receiver = Shared` and uses `&self` in both
hooks. Another chooses `Receiver = Exclusive` and uses `&mut self`.
The substituted signatures have to match exactly. A generic caller can
forward a place at the same abstract mode. It can read from that place.
It needs evidence of exclusive mode to write, and an operation whose
signature allows mutation invalidates affected facts unless its contract
preserves them. A caller that only has a shared alias needs evidence of
shared mode to use it as the receiver. The unresolved design must specify
creation and overlap of abstract borrows, how mode equalities are carried,
and what guarantees calls may state across abstract mode.

The same annotation could express a single configurable permission, as
in `needs(p: borrow<Self::Access> Self::Authority)`. A checker retains
separate place and restoration checks for each contract entry. A single
borrow of `(ClockRead, ReportAccess)` still has a single mode for the
whole tuple. Mixed shared clock and exclusive report remain separate
entries. Variadic contracts and by-value modes are separate questions.

The scope build must check the receiver mode and its hold independently
in Lean and Rust Core. Existing lifetime-specific logic verifies the
exclusive parent of the current shared view. Replacing that path has to
carry the same evidence through entry, the body and exit, including
returning to the original place with its invariant restored. A mode
does not by itself establish the origin or extent of a reborrow.

## Tradeoff

The two-trait design can use concrete parameter modes in the existing
type and ownership checkers. Both traits can share cleanup machinery,
but generic clients repeat bounds and entry signatures. A receiver
that implements both needs an explicit selection rule. The associated
mode design gives a single generic API when one receiver mode per
implementation suffices. It adds mode parameters or projections to
checked signatures, abstract place operations and Core evidence.
Modes can be fixed in specialization. A dictionary build needs an ABI
that can forward either borrowed place without rechecking ownership
at runtime. Its adapter cost and compile-time impact need measurement.

The build plan now uses an associated borrow mode for the scope receiver.
A small model should check a shared scope, a mutable lender, and a generic
wrapper that forwards either without duplicating its body. The exact
grammar, constraints on abstract borrowing, and ABI lowering still need
to be specified and checked.

## Proposed initial abstract borrow boundary

An unresolved mode covers both existing modes. It can be read through and
forwarded with the same mode. A write through it requires the signature or
an associated equality to establish exclusive mode. A call that could
write through it uses the existing exclusive-call fact invalidation and
restoration rules.

For example, suppose `run<M>(borrow<M> S)` forwards the receiver to the two
hooks. In a generic caller, should `run<M>(borrow<M> owned)` work when
`owned` is a mutable local and `M` is still abstract?

- **Allow creation from an exclusive place.** An owned mutable place or
  an exclusive alias can supply either mode. Check its extent and overlap
  as potentially exclusive until the loan ends. A shared alias needs an
  established shared mode. This makes a generic caller able to construct
  and scope a local descriptor. It also rejects overlapping borrows when
  a separately checked generic body does not know the mode.
- **Allow forwarding only.** An abstract borrow originates at a site where
  the mode is known and generic code only reborrows a place already
  supplied at that mode. This simplifies abstract loan creation. A
  generic caller that owns a descriptor cannot scope it directly without
  learning the mode or moving the operation to a mode-specific caller.

The recommended first rule is creation from an exclusive place with
conservative overlap. Check the concrete pair of modes in Lean before
fixing the grammar. Both options target the existing one-pointer ABI for
borrowed runtime parameters. Dictionary builds should not carry a runtime
mode or test ownership. An implementation's concrete behavior still
comes from its checked method body.

## Log

### 2026-12-06, RFC 0015 adversarial review

Raised after comparing the proposed generic scope signatures against the
existing checked `Lend held` rule and its exclusive parent hold.


### 2026-12-06, owner requested a mode abstraction comparison

The owner asked to explore a language-level borrow mode alongside the
two-protocol proposal and compare it with separate `Needs` and
`NeedsMut` associated types. Added the forwarding example and the
limits of a single borrow of a tuple. No receiver-mode design is
decided.

### 2026-12-06, owner scheduled explicit borrow modes

The owner agreed to support explicit modes in the grammar and asked to
add the full-pipeline feature to the plan. Scope's shared and exclusive
receivers are the first use. Keep the syntax in this issue schematic
while specifying its grammar and the remaining checking rules.
