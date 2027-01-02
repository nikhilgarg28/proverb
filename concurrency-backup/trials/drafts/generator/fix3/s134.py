import sys; sys.path.insert(0,'/tmp/gen/fix3')
from lib import Ch
c=Ch('spec/134-proposed-threads.md')
# 2: a retire is a plain write
c.sub("""An implementation proves that `reads`, `writes` and `stores` (`corp.trait`) hold only for accesses that the stake allows, and that no exchange adds an access: what a stake is exchanged for allows no access that the stake does not.""",
"""An implementation proves that `reads`, `writes` and `stores` (`corp.trait`) hold only for accesses that the stake allows, that the stake which a retire takes back allows a plain write of every byte of the block, and that no exchange adds an access: what a stake is exchanged for allows no access that the stake does not.""")
# 1, 2, 4, 10
c.set('mach.atomic.step',"""
A Corp says what may lie with a value at a location that atomic steps use: `brings(l, v, d)` holds when the stake `d` may lie with the value `v` at `l`. Every atomic write leaves such a stake there, its *deposit*, which no thread has until a step takes it. The books say nothing of the value at such a location, because a thread learns it only by a step of its own.

Where a deposit at `l` owns something (`corp.owns`), an implementation proves that the books have a stake which is in no deposit and allows a step at `l`. So nobody can give up the last right to a place in the same step that leaves something of value there.

An atomic step at `l` uses a claim to a stake `x` that allows it. The claim is given to the step, or only lent to it with `&`. The caller proves what follows for every value `v` of the location's type and every deposit `d` with `brings(l, v, d)` that is valid together with `x`. It may assume nothing else of the value there, and nothing of the value at another such location.

- Before the step, an exchange that the Corp allows (`corp.trait`) makes of `x` a part that is *kept* and a part that is *sent*. Of a claim that is only lent, all is kept.
- A step that reads and writes in one, and writes `w`, makes of `d` and what is sent a part that is *taken* and a new deposit `d2` with `brings(l, w, d2)`, again by such an exchange.
- A `store` of `w` makes its deposit of what is sent alone and takes nothing. Nobody can take `d` any more, so the caller proves that `d` owns nothing.
- A step that only loads sends nothing and leaves `d` as it is. What it takes is a copy of the part of `d` that is equal to itself joined with itself.
- The caller then has a claim to what is kept, joined with what is taken. If its claim was only lent, it gets a new one, to what is taken.

What the threads pass on this way needs an order:

- If something is sent, the step is a release: `Release`, `AcqRel` or `SeqCst`, or a weaker one after a `fence` with one of these orders by the same thread, which had what it sends at the fence and has not used it since.
- If something is taken, the step is an acquire: `Acquire`, `AcqRel` or `SeqCst`, or a weaker one, where what is taken can be used, in a step or in a proof, only after a `fence` with one of these orders by the same thread.
- What is taken needs no order if it says nothing that `x` does not. That is so when, joined with `x`, it allows only what `x` allows, and each stake that may lie at another location of the Corp and is valid together with `x` is valid together with both. So `Arc::clone`, which is lent one owner's claim and takes another one, is `Relaxed`.
- What goes from `d` straight to `d2` needs no order.

A thread whose stake allows a plain write of `l` may use `l` with plain accesses. It takes and leaves the deposit as a step that reads and writes in one does, and needs no order for it, since every other thread has given up its right to `l` before.

`SeqCst` gives a proof what `AcqRel` gives. A protocol that rests on one order of the steps at several locations, such as a lock of two flags where each thread sets one and then reads the other, has no proof by this rule, and its step is `trusted`.

A step for which this does not hold with the order it names has no proof, so a protocol with too weak an order is refused where it is written, and its users see nothing of it.
""")
c.set('fn.closure.generics',"""
A closure may name the generic parameters of the method that it implements, in angle brackets between its captures and its parameters: `[n]<t> |x| ..`. The list of captures is then always written, as `[]` where there are none, because an expression that begins with `<` is a qualified path. There are as many names as the method has parameters, in the same order, and each has the kind and the bounds that the method states. A bound may be written too, and is then the method's. The body may use the names, and so may the types of the closure's parameters and the entries of its `needs`. Where no bound says which trait the closure implements, such names are an error, as they are in a closure type.

```proverb
fn draw<t: ThreadId>(n: u32) needs(&Current<t>) { .. }

spawn([n]<t> || draw<t>(n))          // the `t` of the new thread
```

Each call of the closure says anew what they stand for. They are no part of the closure's type, so what is lent for a call alone, as in `[ten]<k> |x: Ref<k, u32>| x.get() < ten`, does not keep the closure in any block.
""")
c.sub("""It can only keep that handle or wait for itself, so it never ends, and nothing that it holds is dropped or freed early.""",
"""Its own result cannot hold the handle (`types.owner.circle`), so it can only keep it or wait for itself. It never ends, and nothing that it holds is dropped or freed early.""")
c.sub("""An implementation outside std is `trusted` for the claim that its handle is all that reaches the storage.""",
"""Only the use of a static calls `at`, as only `using` calls `enter` (`ops.using.only`), so there is one handle to each storage. An implementation outside std is `trusted` for the claim that its handle is all that reaches the storage.""")
c.sub("""It leads to no root permission (`types.owner`), so a function that lists only `&Globals` finds no `Abort` in a static. What a hidden type owns does not count here, where no method of its bounds gives something that leads to a root:""",
"""It reaches no root permission (`types.class.send`), not even by a `Weak`, so a function that lists only `&Globals` finds no `Abort` in a static. What a hidden type reaches does not count here, where no method of its bounds gives or lends something that reaches a root:""")
c.sub("""The one member of that trait is a proof that every value which the permission's stake owns (`corp.owns`) has a type among its type arguments.""",
"""The one member of that trait is a proof that every value to which the permission's stake *has a way* has a type among its type arguments. A stake has a way to a value that it owns (`corp.owns`), and to one that a deposit may own at a location where it allows a step (`mach.atomic.step`).""")
c.sub("""Each of the three has one member, a proof about the permission's Corp: that no other stake that is valid together with this one owns the value, that no claim lets its holder write the value while this one is lent, and that the stake owns nothing (`corp.owns`).""",
"""Each of the three has one member, a proof about the permission's Corp. For `Sole` it is that no other stake that is valid together with this one has a way to the value. For `Still` it is that while this one is lent, no claim lets its holder write or take the value. For `Bare` it is that the stake owns nothing, and that no deposit does either when every stake that is in no deposit belongs to a permission with `Bare`.""")
c.sub("""`Receiver<T>` is both. `Weak<T>` and `Sender<T>` are bare.""",
"""`Receiver<T>` and the handles `Thread<R>`, `ScopedThread<k, R>`, `Fiber<R>` and `ScopedFiber<k, R>` are both, over what they give. `Weak<T>` and `Sender<T>` are bare.""")
c.sub("""If looking up leads to itself with arguments that grow, the associated type leads to every type that an implementation of its trait defines for it.""",
"""The associated type of a hidden type, and one whose look-up leads to itself with arguments that grow, leads to every type that an implementation of its trait defines for it.""")
c.sub("""| `syntax.closure.needs`, `fn.closure.needs.about` (chapter 133) | the parameter list may begin with names in angle brackets, and an entry may mention them (`fn.closure.generics`) |""",
"""| `syntax.closure.direct`, `fn.closure.needs.about` (chapters 91 and 133) | names in angle brackets may stand between the captures and the parameters, and an entry may mention them (`fn.closure.generics`) |""")
c.sub("""| `corp.trait` | an implementation also proves `corp.apart`, and states `brings` for the locations that atomic steps use |""",
"""| `corp.trait` | an implementation also proves `corp.apart`, and for the locations that atomic steps use states `brings` and proves what `mach.atomic.step` asks of its books |""")
c.save()
