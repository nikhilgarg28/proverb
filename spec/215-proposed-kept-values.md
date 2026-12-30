# 215. Values that a scope keeps

This chapter is the text of [RFC 0215](../design/rfcs/0215-what-a-scope-keeps.md). It adds to the scope traits of
[chapter 145](145-proposed-block-lifetimes.md) and [chapter 150](150-proposed-waiting-and-fibers.md).

r[ops.using.kept]
`During` and `DuringMut` have one more associated type, `Kept`, for a value that a block keeps
from its start to its end:

```
type Kept: ?Discard + ?Send;
logic fn kept(s: ModelOf<Self>, v: ModelOf<Kept>) -> Prop;    // `During` only
```

`Kept` has no parameter for the key, so its type cannot mention it: the key's time is over when
`exit` gets the value (`ops.using.key`). It may be any type, `Fungible` or not.

`enter` returns `(x: Inside<k>, kept: Kept)`, and `exit` takes `kept: Kept` as its last parameter. In
`During`, the last entry that `enter` gives is `@(Self::kept(self, kept))`, and `exit` needs the
same proposition right after `@(over(k))`. The block passes that proof from one to the other. Its
body does not know the proposition, and what it should know belongs in `entered`. `DuringMut` has no
`kept`, since its body may write the scope.

The block owns the value, in a local of its own that is declared outside the body, as the one for a
permission `Held` is (`elab.hold`). The value has no name in the source, and a call in the body does
not find it among the permissions in scope. Every exit of the block passes it to `exit`. Each
component of a head keeps its own value, also where the head is one place of a tuple type
(`ops.using.period.one`).

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `ops.using.period` (chapter 145) | the two traits also gain `Kept`, and `During` the function `kept` |
| `core.check.enter.key`, `core.check.enter.pinned`, `elab.hold` | `enter` may return more than the value for the body, and `exit` may take ordinary arguments beside the place |
