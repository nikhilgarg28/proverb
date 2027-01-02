R='/home/user/proverb/issues/'
def ed(f,pairs):
    s=open(R+f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a); s=s.replace(a,b)
    open(R+f,'w').write(s)
ed('threads-and-shared-memory.md',[
("15. An atomic instruction in asm promises what one call of std does.\n",
"""15. An atomic instruction in asm promises what one call of std does.
16. A closure may name the generic parameters of the method that it implements, `spawn([n]<t> || draw<t>(n))`, as C++20 writes it. The first
    proposal was `|<t>|`. Without captures it is `[]<t> || ..`, because `<t> ..` begins as `<T as Trait>::f` does.
"""),
("""17. `ThreadLocal::release` takes only the cell that `acquire` of the same static gave.

### 2026-12-26, asked

May a closure name the generic parameter of the method that it implements, `spawn([n] |<t>| draw<t>(n))`? Without it a job that calls something tied
to its thread is a struct with its own `impl Job`. The text assumes yes (`fn.closure.generics`).
""","""17. `ThreadLocal::release` takes only the cell that `acquire` of the same static gave.
18. What an atomic step sends always needs a release, and what it takes an acquire, unless it tells the thread nothing that it didn't know.
    An earlier text let through what "adds no access" without an order. A proof could then exclude a value that the machine still returns.
19. Where something of value lies with an atomic, a right to get at it is left with somebody. Otherwise a value could be lost by one store.
20. A permission counts as over what it can take from an atomic's place too, not only over what it owns. Otherwise a home-made slot could
    pass an `Rc` between threads.
21. A thread's or fiber's handle counts as shared and open, so the result of a thread can't hold the thread's own handle.
22. No static reaches a root, not even through a `Weak`.
"""),
])
ed('runtimes-io-and-simulation.md',[
("""10. The job of `rt.start` and its result lead to no `Runtime`. Otherwise a runtime could be owned by its own fiber and be lost.
11. In a simulation each thread of a program is a real one, and one runs at a time.
""","""10. The job of `rt.start` and its result reach no `Runtime`, not even by a weak handle, and no `ThreadLocal` holds one. Otherwise a runtime
    could be owned by its own fiber and be lost.
11. In a simulation each thread of a program is a real one, and one runs at a time.
12. `sim::check` gives a failure that names the seed. Only a run that aborts ends the process.
"""),
])
