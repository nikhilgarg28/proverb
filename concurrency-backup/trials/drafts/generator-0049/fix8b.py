p='/home/user/rfc0049/spec/49-proposed-drop-contracts.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("""`values.drop.` rules to chapter 3, `mem.containers.drop` to chapter 9 and
`core.check.merged` to chapter 13.""","""`values.drop.` rules to chapter 3, `mem.alloc.needs` and
`mem.containers.drop` to chapter 9 and `core.check.merged` to chapter 13.""")
r("""declares two associated types, `Needs` and `NeedsMut`, and the method has
`needs(&Needs, &mut NeedsMut)`. An implementation""","""declares two associated types, `Needs` and `NeedsMut`, and the method has
`needs(&Needs, &mut NeedsMut)`, beside what it asks of every implementation. So
does each such method if there are more. An implementation""")
r("""for a type parameter (P0263). `Iterator`, `Drop`, and the traits that the
library declares for closures to implement
([fn.closure.needs.type](133-proposed-closure-needs.md)) are declared so.""","""for a type parameter (P0263). `Iterator`, `Drop`, `Allocator`
(`mem.alloc.needs`), and the traits that the library declares for closures to
implement ([fn.closure.needs.type](133-proposed-closure-needs.md)) are declared
so.""")
r("""  (`perm.merged`), where a type that is no `Merged` is one side. With no side
  it is `()`, with one it is that type, and with more it is their `Merged`,
  nested to the right.""","""  (`perm.merged`), where a type that is no `Merged` is one side. Each side is
  written as its parts: as that type if there is one, and as their tuple if
  there are more. With no side it is `()`, with one it is that side, and with
  more it is their `Merged`, nested to the right.""")
r("""r[mem.containers.drop]
`Vec<T, A>`""","""r[mem.alloc.needs]
`Allocator` has the two types of `gen.trait.perm.modes`, and both of its
methods borrow them, `alloc` beside `&Heap`:

```
pub trait Allocator: Fungible {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    logic fn id() -> Issuer;
    fn alloc(&mut self, size: usize, align: usize) -> Option<..>
        needs(&Heap, &Needs, &mut NeedsMut, ..);
    fn free<a: Loc, n: Nat>(&mut self, raw: Raw<a, n>)
        needs(&Needs, &mut NeedsMut, ..);
}
```

An allocator names in them what its methods use beside itself and `Heap`: an
allocator that it gets memory from and does not own, or what it takes to wait
for a lock. Both are `()` for `Malloc` and `NoPages`. `Arena<k, B>` owns `B`
and has the two types of `B`. Its `reset`, `finish` and `finish_in`, which
return pages to `B`, borrow them too.

A function that asks an allocator `A` for memory, or gives some back, and does
not know which type `A` is, needs `&A::Needs` and `&mut A::NeedsMut` beside
`&mut A`. So do the functions of `Vec` and `Box` that need `&mut A`. These are
three entries whatever stands behind `A`, because each allocator names in its
own two types what the one behind it needs. Where `A` is known and needs
nothing of its own, the two have no parts and ask for nothing.

r[mem.containers.drop]
`Vec<T, A>`""")
r("""    type Needs = T::Needs;
    type NeedsMut = Merged<A, T::NeedsMut>;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

`Box` has""","""    type Needs = (A::Needs, T::Needs);
    type NeedsMut = Merged<(A, A::NeedsMut), T::NeedsMut>;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}
```

`Box` has""")
r("""- The rule is the same for every allocator. A container is dropped where
  `&mut A` can be lent, and nowhere else. So it is never `Discard`.""","""- The rule is the same for every allocator. A container is dropped where
  `&mut A` can be lent and what `A` needs itself (`mem.alloc.needs`), and
  nowhere else. So it is never `Discard`.""")
r("""| `mem.containers`, `mem.alloc.heap` | "None implements `Drop`" is replaced by `mem.containers.drop`. A container is still ended by a call that takes the allocator where its elements cannot be dropped |""","""| `mem.containers`, `mem.alloc.heap` | "None implements `Drop`" is replaced by `mem.containers.drop`. A container is still ended by a call that takes the allocator where its elements cannot be dropped |
| `mem.alloc.trait`, `mem.alloc.heap` | `Allocator` is declared as `mem.alloc.needs` says. `free` borrows the two types as `alloc` does. `Heap` is an entry of `alloc` itself and not the `Needs` of `Malloc` |
| `mem.alloc.arena` | `Arena<k, B>` has the `Needs` and `NeedsMut` of `B`, and `reset`, `finish` and `finish_in` borrow them. It still owns `B` |""")
open(p,'w').write(s)

p='/tmp/gen49/rfc/0049.md'
s=open(p).read()
r("""`Allocator` stays as it is. An earlier version of this RFC gave it `NeedsMut` too. By now its methods take the allocator as `&mut self` and `alloc` lists `&Heap` directly, so there is nothing left for an implementation to choose.
""","""### What an allocator needs itself

`Allocator` is such a trait too. `Malloc` needs nothing beside itself, and neither does an arena over it. But an allocator may share its source of memory with others, or wait for a lock. Today it can't say so, because `alloc` has one contract for all of them:

```proverb-loose
// Lends at most 4096 bytes at a time, from an arena that others use too.
impl<k: ArenaKey> Allocator for Small<k> {
    type Needs = ();
    type NeedsMut = Arena<k, Malloc>;
    ..
}

fn close<k: ArenaKey>(v: Vec<u8, Small<k>>) needs(&mut Small<k>, &mut Arena<k, Malloc>) {}
```

Code that is generic over allocators passes these on:

```proverb-loose
fn close_any<A: ?Discard + Allocator>(v: Vec<u8, A>) needs(&mut A, &A::Needs, &mut A::NeedsMut) {}
```

That is the price: two more entries in each such function, about 17 of them in std today. Code that names its allocator writes nothing new. A function that is meant only for allocators without needs says `A: ?Discard + Allocator<Needs = (), NeedsMut = ()>` and keeps the one entry.

[RFC 0152](0152-arenas-over-any-allocator.md) let an arena own the allocator of its pages, because a trait that names an inner allocator would cost every generic function one entry more for each arena inside an arena. With these two types it is two entries at any depth, since each allocator names what the one behind it needs. An arena still owns its pages' allocator. That saves its callers an entry, and
its pages are its own. What RFC 0152 left for later, an allocator that borrows the one behind it, can now be written.
""")
r("""    type Needs = T::Needs;
    type NeedsMut = Merged<A, T::NeedsMut>;
    ..""","""    type Needs = (A::Needs, T::Needs);
    type NeedsMut = Merged<(A, A::NeedsMut), T::NeedsMut>;
    ..""")
r("""2. A trait whose method borrows permissions that the implementation chooses states them in two associated types: `Needs` for what is borrowed with `&` and `NeedsMut` for what is borrowed with `&mut`.""","""2. A trait whose method borrows permissions that the implementation chooses states them in two associated types: `Needs` for what is borrowed with `&` and `NeedsMut` for what is borrowed with `&mut`. `Iterator`, `Allocator` and the traits for closures do.""")
r("""`Iterator` and the closure traits of std get `NeedsMut`, so each implementation gets a line and each generic function over them an entry.""","""`Iterator` and the closure traits of std get `NeedsMut`, so each implementation gets a line and each generic function over them an entry. `Allocator` gets both types.""")
r("""- the examples that spell the contract of `Drop`, `Iterator` or a closure trait.""","""- the examples that spell the contract of `Drop`, `Iterator`, `Allocator` or a closure trait;
- the examples that are generic over an allocator and use it, such as `litmus/allocator/arena-fixed-size.accept.prvb`. They list what it needs.""")
r("""`NeedsMut` on `Iterator` and the closure traits;""","""`NeedsMut` on `Iterator` and the closure traits, and both types on `Allocator`;""")
r("""- **`Merged` as a shorthand""","""- **`Allocator` without needs of its own.** No entry more for generic code. Then an allocator has to own or make whatever it uses, so two of them can't share an arena, and one behind a lock can't list `&mut Suspend`.
- **`Merged` as a shorthand""")
open(p,'w').write(s)

p='/tmp/gen49/t49.py'
s=open(p).read()
r("""(D,"vector-without-its-arena","reject",""","""(D,"allocator-shares-an-arena","accept","May an allocator get its memory from an arena that others use too, by naming it in its NeedsMut?","mem.alloc.needs mem.containers.drop",SMALL+'''
pub fn close<k: ArenaKey>(v: Vec<u8, Small<k>>) needs(&mut Small<k>, &mut Arena<k, Malloc>) {}
'''),
(D,"allocator-without-what-it-needs","reject","Is a vector dropped where its allocator is in scope and what that needs is not?","mem.alloc.needs mem.containers.drop",SMALL+'''
pub fn close<k: ArenaKey>(v: Vec<u8, Small<k>>) needs(&mut Small<k>) {}
''',"is dropped here and its `drop` needs `&mut Arena"),
(D,"allocator-and-its-source-in-one-vector","accept","Is an arena needed once by a vector in it whose elements get their memory from it through another allocator?","mem.alloc.needs mem.containers.drop perm.merged",SMALL+'''
pub fn close<k: ArenaKey>(v: Vec<Vec<u8, Small<k>>, Arena<k, Malloc>>) needs(&mut Small<k>, &mut Arena<k, Malloc>) {}
'''),
(D,"generic-allocator","accept","May code that is generic over allocators drop a vector where it lists what the allocator needs?","mem.alloc.needs mem.containers.drop",'''
pub fn close<A: ?Discard + Allocator>(v: Vec<u8, A>) needs(&mut A, &A::Needs, &mut A::NeedsMut) {}
pub fn client(v: Vec<u8, Malloc>) needs(&mut Malloc) { close(v) }
'''),
(D,"generic-allocator-needs-left-out","reject","May code that is generic over allocators leave out what the allocator needs?","mem.alloc.needs mem.containers.drop",'''
pub fn close<A: ?Discard + Allocator>(v: Vec<u8, A>) needs(&mut A) {}
''',"is dropped here and its `drop` needs `&A::Needs`"),
(D,"generic-allocator-without-needs","accept","May generic code take only allocators that need nothing beside themselves?","mem.alloc.needs",'''
pub fn close<A: ?Discard + Allocator<Needs = (), NeedsMut = ()>>(v: Vec<u8, A>) needs(&mut A) {}
pub fn client<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>) needs(&mut Arena<k, Malloc>) { close(v) }
'''),
(D,"vector-without-its-arena","reject",""")
r("""def zip(kind,""","""SMALL='''
use foundation::logical::{Nat, sym, trans};
use foundation::mem::{Loc, is_pow2};
use foundation::perm::Fungible;
use std::perm::Heap;
use std::alloc::Raw;
use std::vec::Vec;

// Lends at most 4096 bytes at a time, from an arena that others use too.
pub struct Small<k: ArenaKey> {}

impl<k: ArenaKey> Small<k> {
    logic fn id_is() -> @(<Small<k> as Allocator>::id() === <Arena<k, Malloc> as Allocator>::id()) {
        prove!(<Small<k> as Allocator>::id() === unfold!(<Small<k> as Allocator>::id()))
    }
}

impl<k: ArenaKey> Fungible for Small<k> {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}

impl<k: ArenaKey> Allocator for Small<k> {
    type Needs = ();
    type NeedsMut = Arena<k, Malloc>;

    logic fn id() -> Issuer { <Arena<k, Malloc> as Allocator>::id() }

    fn alloc(&mut self, size: usize, align: usize)
        -> Option<(a: Loc, n: Nat, raw: Raw<a, n>, h: @(n === size
            && raw.ticket.issuer() === Self::id() && raw.bytes.align() >= align))>
        needs(&Heap, &Needs, arena: &mut NeedsMut, @(size > 0 && is_pow2(align)))
    {
        if size > 4096 { None } else { match arena.alloc(size, align) {
            None => None,
            Some((a, n, raw, h)) => {
                let from: @(raw.ticket.issuer() === <Arena<k, Malloc> as Allocator>::id()) = _;
                let ours: @(raw.ticket.issuer() === <Small<k> as Allocator>::id()) = trans(from, sym(Small<k>::id_is()));
                let sized: @(n === size && raw.bytes.align() >= align) = _;
                Some((a, n, raw, _))
            }
        } }
    }

    fn free<a: Loc, n: Nat>(&mut self, raw: Raw<a, n>)
        needs(&Needs, arena: &mut NeedsMut, @(n > 0 && raw.ticket.issuer() === Self::id()))
    {
        let ours: @(raw.ticket.issuer() === <Small<k> as Allocator>::id()) = _;
        let from: @(raw.ticket.issuer() === <Arena<k, Malloc> as Allocator>::id()) = trans(ours, Small<k>::id_is());
        arena.free(raw)
    }
}
'''
def zip(kind,""")
r("""('Allocator','Arena','ArenaKey','Malloc')""","""('Allocator','Arena','ArenaKey','Issuer','Malloc','Raw')""")
open(p,'w').write(s)
