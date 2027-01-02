def sub(p,pairs):
    s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
W='/home/user/rfc0049/'
sub(W+'spec/49-proposed-drop-contracts.md',[
("""no caller can lend both. Such a type puts that permission in its `NeedsMut`
only, and so has to know its parts.
""","""no caller can lend both. Such a type puts that permission in its `NeedsMut`
only, and so has to know its parts. A closure that only reads a permission may
have a `&mut` entry for it, and then goes with a part that changes it.

A closure passed for a closure type such as `|A| -> R` has its permissions
borrowed by the call that passes it, until that call returns
([fn.closure.needs.lent](133-proposed-closure-needs.md)), since the function
may call it at any time. So that call lends none of them to a `NeedsMut` as
well. It is rejected as one that needs two permissions, and the error names the
closure and its entry.
"""),
("""At the end of a `using` block the drops of its locals come before anything that
ends the block,""","""At the end of a `using` block, on every way out, the drops of its locals come
before anything that ends the block,"""),
])
sub('/tmp/gen49/rfc/0049.md',[
("""Two gaps stay. A closure that is passed straight to a function which only calls it, as in `it.for_each(|x| needs(&mut Suspend) { .. })`, borrows its permissions for the whole call (RFC 0133). If the iterator waits as well, the two meet there. An adapter that takes the closure's type as a
parameter, as `Map` does, has no such problem.

The other one: if one part borrows a permission with `&` and the other borrows it with `&mut`, generic code can't combine them, since `Needs` and `NeedsMut` are lent together. A type that knows its parts lists the permission in `NeedsMut` only. The derive below does that too.
""","""### What `Merged` doesn't cover

**A closure for a closure type.** If the iterator waits and the closure does too, `for_each` is refused and a loop is not:

```proverb-loose
rows.for_each([&mut sink] |row| needs(&mut Suspend) { sink.write_row(row); });   // error: `Suspend` is needed twice

for row in rows { sink.write_row(row); }                                         // fine
```

The parameter of `for_each` has the type `|Item|`, which says nothing about permissions (RFC 0133). So the call has to lend the closure what it needs for as long as `for_each` runs. That can't be relaxed for one function without a word in its type: a function with such a parameter may also call it in a lock block, and
there the closure must not have `Suspend`.

`map` can do it, because its parameter is a type `F: Mapper` with an `F::NeedsMut` that a signature can name. `for_each` could take one as well. But such a closure is a value that may be stored, so it can't hold a borrow like `[&mut sink]`, and that is what most uses of `for_each` have. The loop does the same work and needs
no closure, so `for_each` stays as it is, and the error points to the loop.

**`&` in one part and `&mut` in the other.** Generic code can't combine these, since `Needs` and `NeedsMut` are lent together. A type that knows its parts lists the permission in `NeedsMut` only, and the derive below does so too. A closure can do the same. One that only asks whether it was cancelled goes with an iterator that waits if it is
written with `&mut`:

```proverb-loose
rows.map(|row| needs(&mut Suspend) { if cancelled() { None } else { Some(row) } })   // `cancelled` borrows `&Suspend`
```
"""),
("It names the value, the point and the need, and where the permission went if it was moved |","It names the value, the point and the need, and where the permission went if it was moved. The existing error for a permission that is needed twice names the closure and its entry if one of the two is a closure's, and for `for_each` suggests a loop |"),
("""- **A `using` block** ends after its locals are dropped, so they can still use the permission that the block holds. A value that borrows from the lent place is dropped while the loan lasts.""","""- **A `using` block** ends after its locals are dropped, so they can still use the permission that the block holds. A value that borrows from the lent place is dropped while the loan lasts. In the block of a group of fibers they are dropped while the fibers still run. If a `drop` waits for a fiber that ends only when the
  group cancels it, the value has to be declared before the block. RFC 0150 has an example."""),
])
s=open('/tmp/gen49/t49.py').read()
a='(P,"generic-omits-mut","reject",'
assert s.count(a)==1
s=s.replace(a,'''(P,"for-each-and-iterator-one-permission","reject","May a closure passed for a closure type borrow what the iterator borrows in the same call?","gen.trait.perm.modes",J+SRC+CO+\'\'\'
fn note() needs(&mut Journal) {}
fn each<S: Source>(mut s: S, f: |u32|) needs(&S::Needs, &mut S::NeedsMut) { f(s.next()) }
pub fn client() needs(&mut Journal) { each(Counter { n: 0 }, |x| needs(&mut Journal) { note(); }) }
\'\'\',"needs two permissions of type `Journal`"),
(P,"loop-and-iterator-one-permission","accept","May the body of a loop use the permission that the iterator borrows for each step?","gen.trait.perm.modes",J+\'\'\'
pub struct Rows { left: u32 }
impl Iterator for Rows {
    type Item = u32;
    type Needs = ();
    type NeedsMut = Journal;
    fn next(&mut self) -> Option<u32> needs(&Needs, &mut NeedsMut) {
        if self.left == 0 { return None; }
        self.left -= 1;
        Some(self.left)
    }
}
fn note() needs(&mut Journal) {}
pub fn client(rows: Rows) needs(&mut Journal) { for x in rows { note(); } }
\'\'\'),
(P,"closure-reads-what-the-iterator-changes","accept","May a stored closure that only reads a permission list it with `&mut`, and share it with a part that changes it?","gen.trait.perm.modes perm.merged",JM+SRC+CO+STEP+\'\'\'
fn peek() -> u32 needs(&Journal) { 0 }
pub fn client() -> u32 needs(&mut Journal) { feed(Counter { n: 0 }, |x| needs(&mut Journal) { x.wrapping_add(peek()) }) }
\'\'\'),
(P,"closure-shares-what-the-iterator-changes","reject","May a stored closure list a permission with `&` that the other part borrows with `&mut`?","gen.trait.perm.modes perm.merged",JM+SRC+CO+STEP+\'\'\'
fn peek() -> u32 needs(&Journal) { 0 }
pub fn client() -> u32 needs(&mut Journal) { feed(Counter { n: 0 }, |x| needs(&Journal) { x.wrapping_add(peek()) }) }
\'\'\',"needs two permissions of type `Journal`"),
'''+a)
a="SHELF='''"
assert s.count(a)==1
s=s.replace(a,"""STEP='''
pub trait Step {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn step(&mut self, x: u32) -> u32 needs(&Needs, &mut NeedsMut);
}
fn feed<S: Source, F: Step>(mut s: S, mut f: F) -> u32
    needs(&S::Needs, &F::Needs, &mut Merged<S::NeedsMut, F::NeedsMut>)
{
    f.step(s.next())
}
'''
"""+a)
open('/tmp/gen49/t49.py','w').write(s)
