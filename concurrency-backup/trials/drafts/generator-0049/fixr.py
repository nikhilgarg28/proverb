p='/tmp/gen49/t49.py'; s=open(p).read()
a='''#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }
pub fn name<k: ArenaKey>(t: Tree) -> Vec<u8, Malloc> needs(&mut Arena<k, Malloc>) { t.name }
\'\'\',"is dropped here and its `drop` needs `&mut Malloc`"),'''
assert s.count(a)==1
s=s.replace(a,'''#[derive(Drop)]
pub struct Table<k: ArenaKey> { name: Vec<u8, Malloc>, rows: Vec<u8, Arena<k, Malloc>> }
pub fn name<k: ArenaKey>(t: Table<k>) -> Vec<u8, Malloc> needs(&mut Malloc) { t.name }
\'\'\',"is dropped here and its `drop` needs `&mut Arena"),''')
open(p,'w').write(s)
p='/tmp/gen49/rfc/0049.md'; s=open(p).read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:90]); s=s.replace(a,b)
rep('''Tuples of permissions are equal if their parts are. `((), ())` is `()`. Otherwise an adapter over two things that need nothing would need `((), ())`, and
would fail a bound such as `Needs = ()`.
''','''An adapter over two things that need nothing has `type Needs = ((), ());`. Such an entry has no parts, so it asks for nothing and a call leaves it out. `((), ())` and `()` are still two types. If they were one,
`(A, (B, C))` and `(A, B, C)` would have to be one too, and `p.1` would mean two things.
''')
rep('''waits, with a closure that waits: both need the one `&mut Suspend` that a thread has.
''','''waits, with a closure type that waits: both need the one `&mut Suspend` that a thread has.
''')
rep('''- **The body** may use one side at a time. A call that needs parts of both sides at once is refused, since they may be the same permission. After a use of one side, what was known about the other is forgotten.
''','''- **The body** may use one side at a time. A call that needs parts of both sides at once is refused, since they may be the same permission. Once one side has been written or lent with `&mut`, what was known about the other is forgotten.
''')
rep('fn each<A: ?Discard + Fungible, B: ?Discard + Fungible>(..) needs(&mut Merged<A, B>) {','fn each<A: ?Discard + Fungible, B: ?Discard + Fungible>(..) needs(m: &mut Merged<A, B>) {')
rep('''to pass. With `Merged` it always passes one for each part of each side, and two of them may be equal. An empty side is the one case where the type goes away: `Merged<A, ()>` is `A`.
''','''to pass. With `Merged` it always passes one for each part of each side, and two of them may be equal. An empty side passes nothing.
''')
rep('''One gap stays. If one part borrows''','''`Merged` differs from other types of an entry in one more way: there is no value of it, since it only says how two borrows are found. So a parameter may borrow a `Merged` too, but nothing holds one.

Two gaps stay. A closure that is passed straight to a function which only calls it, as in `it.for_each(|x| needs(&mut Suspend) { .. })`, borrows its permissions for the whole call (RFC 0133). If the iterator waits as well, the two meet there. An adapter that takes the closure's type as a
parameter, as `Map` does, has no such problem.

The other one: if one part borrows''')
rep('''## Which''','''## Which''') if '## Which' in s and s.count('## Which')==1 else None
rep('''- **`drop` is not called by name.**''','''- **A `using` block** ends after its locals are dropped, so they can still use the permission that the block holds. A value that borrows from the lent place is dropped while the loan lasts.
- **A type with a `drop` that you write** is dropped as a whole, so it isn't taken apart, as today.
- **`drop` is not called by name.**''')
rep('''Every `Discard` type has the bound `Drop<Gives = ()>`, with empty needs.''','''Every `Discard` type has the bound `Drop<Gives = ()>`, and its needs are empty.''')
rep('''A struct or enum with a field that isn't `Discard` says what it is, as today: it declares `!Discard`, writes its `Drop`, or derives it. The derive is new:
''','''A struct or enum with a field that isn't `Discard` says what it is, as today: it declares `!Discard`, writes its `Drop`, or derives it. The derive is new. It asks the compiler for a `drop` that drops the fields and does nothing else:
''')
rep('''Fields are dropped one after the other, so the derive joins what they need with `Merged`: one `&mut Malloc` is enough for all of `Tree`. A type that contains itself works too, because what the inner values need is what the outer one already has.

Nothing is worked out from the fields without a declaration. So a private field can't change in silence what it takes to drop a type.

A tuple, an array and a closure have no declaration, and nothing in them is hidden. So the compiler supplies for them what the derive would write. A `(Vec<u8, Malloc>, u32)` or a closure that has captured a `Vec` is dropped where `&mut Malloc` is.
''','''Fields are dropped one after the other, so the derive joins what they need with `Merged` and lists each permission type once. One `&mut Malloc` is enough for all of `Tree`. A type that contains itself works too, because what the inner values need is what the outer one already has.

Such a value can still be taken apart, because its `drop` does nothing that dropping the parts wouldn't. That matters, since `Option` and `Result` derive `Drop`:

```proverb-loose
match m { Some(v) => v, None => other }     // m: Option<Vec<u8, Malloc>>
let (v, n) = pair;                          // pair: (Vec<u8, Malloc>, u32)
```

A type whose fields aren't `Discard` doesn't get a `drop` without saying so. Once it derives one, a change of a private field can change what it takes to drop the type. An author who wants to fix that writes the `Drop`.

A tuple, an array and a closure have no declaration, and nothing in them is hidden. So the compiler supplies for them what the derive would. A `(Vec<u8, Malloc>, u32)` or a closure that has captured a `Vec` is dropped where `&mut Malloc` is. A boxed trait value, `Any<|S: Show| -> Box<S, Malloc>>`, is dropped there too. It is linear if what its `drop` needs depends on the hidden type.

This derive is done by the compiler, as those of `Copy` and `!Discard` are, and not by a macro. A macro sees how a field's type is written. It can't see what that type's `drop` needs, or that two types contain each other.
''')
i=s.index("An implementation may ask of a parameter that its `drop` gives nothing"); j=s.index("### `Vec` and `Box`")
s=s[:i]+'''An implementation may ask of a parameter that its `drop` gives nothing, as the one for `Vec` does. It may ask for nothing else that the type doesn't, so that whether a value may be let go doesn't hang on something unrelated. The instances that `Gives = ()` passes by are linear, whatever their fields are:
a `Vec` of linear values has to be emptied, and no `drop` that a type declares is ever skipped.

'''+s[j:]
rep('''`values.drop.before-gives` only permits something, so it has no example of its own that is refused.''','''`values.drop.before-gives` only permits something, so it has no example of its own that is refused.''')
rep('''which is a second exception to `gen.impl.no-blanket`. A trait value hides its type, so its trait has to say that the type is `Discard`, as today |''','''which is a second exception to `gen.impl.no-blanket`. A rule about types that implement `Drop` now speaks of a `drop` that the program writes. A trait value hides a type, which is `Discard` unless its bound says otherwise, as today |''')
rep('''| Contracts, logic and proofs | A drop's needs''','''| `using` blocks | The `exit` takes its permission after the block's locals are dropped, not before (`ops.using.deed`) |
| Contracts, logic and proofs | A drop's needs''')
rep('''| Ownership and permissions | `perm.tuple.parts` replaces `perm.tuple.mut`. `Merged` is a type of a `needs` entry and of nothing else |''','''| Ownership and permissions | `perm.tuple.parts` replaces `perm.tuple.mut`. `Merged` is only ever borrowed. An enum may have a `drop` of its own once [Core refuses to take such a value apart](../../issues/core-case-on-enum-with-drop.md) |''')
rep('''- the examples that spell the contract of `Drop`, `Iterator` or a closure trait.
''','''- `litmus-packages/fn-contract-entries/borrow-separate-places.reject.json`, which asks for a `&mut` tuple from separate permissions;
- the examples that spell the contract of `Drop`, `Iterator` or a closure trait.
''')
rep('''One rule for all allocators is simpler, and a signature then shows that the function may free memory.''','''One rule for all allocators is simpler. Once nothing makes a missing `&mut Malloc` (N8), a signature also shows that the function may free memory.''')
rep('''- **A tuple or a closure with such a part''','''- **One type for tuples with the same parts.** `((), ())` would be `()`, and an adapter over two things without needs would meet a bound `Needs = ()`. But a generic contract about `p.1` would speak of another component once the first one is a tuple. Nothing here needs it.
- **A tuple or a closure with such a part''')
rep('''The owner has answered most choices. The [issue](../../issues/drop-needs-and-gives.md) lists them. Two are open:

- N6: are tuples of permissions equal if their parts are? The text assumes so.
- N8: does''','''The owner has answered most choices. The [issue](../../issues/drop-needs-and-gives.md) lists them, and what the text settles without having asked. One is open:

- N8: does''')
open(p,'w').write(s)
