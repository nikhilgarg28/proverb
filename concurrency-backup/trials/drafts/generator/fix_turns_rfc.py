import re
p='/tmp/gen/t150.py'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("""        First3::A(n) => n.ok_or(Stop::Closed),
        First3::B(yes) => Ok(if yes == Some(true) { 1 } else { 0 }),
        First3::C(_) => Ok(0),
""","""        First3::A(Some(n)) => Ok(n),
        First3::B(Some(yes)) => Ok(if yes { 1 } else { 0 }),
        First3::C(_) => Ok(0),
        First3::A(None) => Err(Stop::Closed),
        First3::B(None) => Err(Stop::Closed),
""")
r("""            First::A(n) => { sum = sum.wrapping_add(n.ok_or(Stop::Closed)?); }
            First::B(n) => { sum = sum.wrapping_sub(n.ok_or(Stop::Closed)?); }
""","""            First::A(Some(n)) => { sum = sum.wrapping_add(n); }
            First::B(Some(n)) => { sum = sum.wrapping_sub(n); }
            First::A(None) => return Err(Stop::Closed),
            First::B(None) => return Err(Stop::Closed),
""")
r("""            First::A(n) => { let _ = n.ok_or(Stop::Closed)?; }
            First::B(n) => { let _ = n.ok_or(Stop::Closed)?; late = late.wrapping_add(1); }
""","""            First::A(Some(_)) => {}
            First::B(Some(_)) => { late = late.wrapping_add(1); }
            First::A(None) => return Err(Stop::Closed),
            First::B(None) => return Err(Stop::Closed),
""")
open(p,'w').write(s)
u=set(open('/tmp/gen/unparsed.txt').read().split()); u.add('fibers/yield-in-a-lock-block.reject')
open('/tmp/gen/unparsed.txt','w').write('\n'.join(sorted(u))+'\n')

p='/tmp/gen/rfc/0150.md'
s=open(p).read(); open('/tmp/gen/rfc/0150.before-turns.md','w').write(s)
r("""### What a block needs and holds
""","""### No fiber keeps its thread to itself by waiting

A fiber gives its thread up where it waits. But a fiber that finds the next message there each time never has to. So std counts: after 128 waits in a row that found what they wait for, the next one
first lets the others run. Nothing shows in signatures, since each of these calls lists `&mut Suspend` anyway, and a program can't rely on it that one of them doesn't let others run.

A long computation doesn't wait at all. It calls `yield_now()` now and then, and lists `&mut Suspend` for it:

```proverb-loose
fn checksum(bytes: &[u8]) -> u32 needs(&mut Suspend) {
    let mut sum = 0u32;
    for i in 0..bytes.len() {
        sum = sum.rotate_left(5).wrapping_add(bytes[i] as u32);
        if i % 65536 == 65535 { yield_now(); }
    }
    sum
}
```

The count is of waits and not of time, so a simulated run (0151) can be repeated. In a simulation the seed decides before each wait whether others run first. So a run finds code that relied on the opposite, which 128 waits in a row would hide.

`yield_now` is in `std::task`, with the other functions that threads and fibers share.

### What a block needs and holds
""")
a=s.index("### Waiting for the first of several things\n"); b=s.index("### What `Deadlock` covers\n")
s=s[:a]+"""### Waiting for the first of several things

```proverb-loose
let mut turns = Turns::new();
while true {
    match turns.select((&mut inbox, &mut tick))? {
        First::A(Some(msg)) => deliver(msg)?,
        First::A(None) => return Ok(()),
        First::B(_) => ping()?,
    }
}
```

`select` takes from exactly one source and leaves the others alone. If several are ready, it takes the one that went longest ago, and `turns` remembers that. If only one is ready, it goes again. So a source that is always ready waits for each other one at most
once, however busy they are, and runs can still be repeated. Nobody has gone yet in a new `Turns`, and then the order in the tuple decides:

```proverb-loose
Turns::new().select((&mut answer, &mut limit))?       // once: if both are there, the answer wins
Turns::new().select((&mut urgent, &mut normal))?      // the same line in a loop: always the urgent one first
```

The sources stand in one tuple, as the locks do in `(&from, &to).lock()`, so there is one `select` for two to eight of them.

A receiver gives an `Option`, which is `None` once nobody can send any more. Such a receiver is always ready. To go on with the others, a loop has an `Option<Receiver<T>>` and sets it to `None`, which is never ready. Any type can take part through the trait `Source`. `select` tries all, lets each note who waits, tries all again and only then sleeps, so nothing that happens in between is missed. Whoever writes a source changes its state first and wakes after that. If a wake reaches a fiber that has meanwhile taken from another
source, the next one that waits there is woken in its place.

"""+s[b:]
r("| `select`, and a timer of the user's own as a `Source` | run |","| `select` over a tuple of any length, by the order of a `Turns`, and a timer of the user's own as a `Source` | run |")
r("| handing a call to a helper thread and back | about 20 µs |","""| handing a call to a helper thread and back | about 20 µs |
| which source `select` takes, in a model: two that are always ready and one that is at every other call, 6,000 calls | 2,250, 2,250 and 1,500 by who went longest ago; 3,000, 3,000 and 0 if it goes on after the one that went last |""")
r("- **Go's `select`** picks at random among those that are ready.","""- **`select` in Go and Tokio** picks at random among those that are ready. Tokio has `biased` for the order as written.
- **Tokio** gives each task [128 operations](https://docs.rs/tokio/latest/tokio/task/coop/index.html) before it has to let others run. Go can also stop a goroutine that computes, by a signal.""")
r("- **Reserving the most that a fiber can ever need.**","""- **`select` that goes by the order as written.** One source that is always ready would keep the rest from ever being taken. The owner chose it at first and changed it on 2026-12-26.
- **`select` that picks at random.** It is fair on average, but a program then can't be repeated without the seed, and no source has a limit to how long it waits.
- **Stopping a fiber that computes, by a signal.** Then other code of its thread could run at any point, also in the middle of a `LocalMutex` block, and `Suspend` would mean nothing.
- **Reserving the most that a fiber can ever need.**""")
open(p,'w').write(s)
p='/tmp/gen/rfc/0151.md'
s=open(p).read(); open('/tmp/gen/rfc/0151.before-turns.md','w').write(s)
r("The scheduler calls it now and then while fibers run, so a busy program still gets its I/O.","The scheduler calls it at the latest after 64 turns while fibers run, so a busy program still gets its I/O.")
open(p,'w').write(s)
