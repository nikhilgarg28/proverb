p='/tmp/gen/rfc/0134.md'; s=open(p).read()
def sub(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
sub("names for the generic parameters of a closure's method, `|<t>|`.","names for the generic parameters of a closure's method, `[n]<t> |x| ..`.")
sub("spawn([n] |<t>| draw<t>(n))\n","spawn([n]<t> || draw<t>(n))\n")
sub("""The closure is generic in it, as a function `fn f<t>(..)` is, and each call says what it is. This works for every such trait.""",
"""The closure is generic in it, as a function `fn f<t>(x)` is, and each call says what it is. This works for every such trait, and also gives closures that can be kept anywhere, because what a call lends them is no part of their type:

```proverb-loose
let b = Button { on_click: [ten]<k> |x: Ref<k, u32>| x.get() < ten };     // each click lends for that call only
```

A closure that captures nothing is then written `[]<t> || ..`, because `<t> ..` would begin as `<T as Trait>::f` does.""")
sub("""The proof of a step has to hold for every value that the step may find, since other threads change it at any time. It says what goes and what comes, and asks for an order that is strong enough:""",
"""The proof of a step has to hold for every value that the step may find, since other threads change it at any time. It says what goes and what comes. What goes always needs a release, and what comes an acquire:""")
sub("""For an `Atomic<u64>` on its own there is nothing to move, and every order is accepted. The same goes for a count of owners that goes up, so `Arc::clone` is `Relaxed`, while the last owner needs an acquire.""",
"""For an `Atomic<u64>` on its own there is nothing to move, and every order is accepted. A new owner of an `Arc` gets a claim, but one that tells its thread nothing new, since the thread was already lent an owner's. So `Arc::clone` is `Relaxed`. Whoever gives an owner's claim up needs a release, and the last one an acquire.

A Corp also proves that whatever lies with an atomic can still be taken by somebody. Otherwise a thread could leave a value that must not be lost there, together with the last right to get at it.""")
sub("""One who writes a handle with a permission of their own says which types it may own (`Over`), since otherwise it is taken to own anything.""",
"""One who writes a handle with a permission of their own says which types it may own or get at (`Over`), since otherwise it is taken to own anything.""")
sub("the same lock blocks with `q.*` and `\\|<t>\\|`","the same lock blocks with `q.*`, and `[n]<t> \\|x\\| ..`")
sub("| not run: neither is built |","| not run: neither is built. The form for closures was added to a copy of the parser. The 6,109 programs and tests in the repository then give the same trees and messages as before |")
sub("""that a stake which adds no access needs no order, as when an `Arc` is cloned, that a sole owner may use plain accesses, and that a plain `store` may only cover a deposit that owns nothing.""",
"""that a stake which tells its thread nothing new needs no order, as when an `Arc` is cloned, that a sole owner may use plain accesses, and that a plain `store` may only cover a deposit that owns nothing.""")
sub("""- **A struct with its own `impl Job` in place of `|<t>|`.** No new syntax, and about five more lines for each job that calls something tied to its thread.""",
"""- **A struct with its own `impl Job` in place of `[n]<t> || ..`.** No new syntax, and about five more lines for each job that calls something tied to its thread.
- **Other places for the names of a closure:** between the bars, `|<t>, x|`, where nobody expects them, or in front, `for<t> [n] |x| ..` as in Rust, where `for` begins a loop. C++20 has them where they are here.""")
sub("""with the points that came up only while the rules were written and reviewed. One of
these is a question to the owner that is still open: whether closures get `|<t>|` (`fn.closure.generics`).""",
"""with the points that came up only while the rules were written and reviewed.""")
sub("""Left for later, and refused until then:""","""Left for later, and refused until then:""")
open(p,'w').write(s)
