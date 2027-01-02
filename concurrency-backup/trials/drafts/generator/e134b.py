import sys; sys.path.insert(0,'/tmp/gen')
from edit import *
d=Doc('/home/user/proverb/spec/134-proposed-threads.md')
d.sub("""`Fungible`, without `Send`, and is lent to the block with `&mut`.
With it `n.lock_in<A>()` takes the lock of a `Mutex<B>`, if `A` *comes before* `B`. One *step* of
this order leads from a type `X` to a type `Y` if""","""`Fungible`, without `Send`, and is lent to the block with `&mut`. With it `n.lock_in<A>()` takes
the lock of a `Mutex<B>`, if `A` *comes before* `B`. That is worked out from *links* between
types. There is one from `X` to `Y` if""")
d.sub("""`A` comes before `B` if steps lead from `A` to `B` and none lead from `B` to `A`.""",
"""`A` comes before `B` if links lead from `A` to `B`, one or several after each other, and none lead
from `B` to `A`.""")
d.sub("""It is an error if steps lead from `B` back to the type
that has it. So of two types that state opposite orders the second one declared is refused, and a
`B` that has an `A` in a plain field, whose lock does not lead to that of `B`, may be locked
inside the lock of an `A` that says `MayLock<B>`.""","""It is an error if links lead from `B` back to the type
that has it, so of two types that state opposite orders the second one declared is refused. A `B`
may have a plain field of the type `A` that says `MayLock<B>`: no link leads from `B` to `A` then,
and the lock of a `Mutex<B>` may be taken inside that of a `Mutex<A>`.""")
d.sub("""type State;                                                       // what else it needs, such as a lock's word
    fn at(place: Ptr<Stored<Self::Start, Self::State>>) -> Self;      // the handle to its storage""",
"""type State;                                                  // what else it needs, as a lock does
    fn at(place: Ptr<Stored<Self::Start, Self::State>>) -> Self; // the handle to its storage""",raw=True)
d.sub("type Start;                                                       // what is written after `=`",
"type Start;                                                  // what is written after `=`",raw=True)
d.save()
