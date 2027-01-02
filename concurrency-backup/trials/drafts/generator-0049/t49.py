import json,os,re,sys
ROOT='/home/user/rfc0049/litmus-packages'
MAN='manifest-version = 1\n[package]\nname = "app"\nversion = "0.1.0"\n[lib]\npath = "main.prvb"\n'
ISSUE='issues/drop-needs-and-gives.md'
J='''
use std::perm::Fungible;

#[derive(Phantom, Fungible)]
pub struct Journal { _seal: () }
'''
CA='''
#[derive(Phantom, Fungible)]
pub struct Cache { _seal: () }
'''
EN='''
pub struct Entry { n: u32 }
impl Drop for Entry {
    type Needs = ();
    type NeedsMut = Journal;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''
FI='''
pub struct File { fd: i32 }
impl Drop for File {
    type Needs = (Globals, Abort);
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { close_fd(self.fd) }
}
fn close_fd(fd: i32) needs(&Globals, &Abort) {}
fn open() -> File needs(&Globals) { File { fd: 3 } }
'''
SRC='''
pub trait Source {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut);
}
'''
CO='''
pub struct Counter { n: u32 }
impl Source for Counter {
    type Needs = ();
    type NeedsMut = Journal;
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) {
        self.n = self.n.wrapping_add(1);
        self.n
    }
}
'''
SMALL='''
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
def zip(kind,body='self.a.next().wrapping_add(self.b.next())'): return '''
pub struct Pair<A, B> { a: A, b: B }
impl<A: Source, B: Source> Source for Pair<A, B> {
    type Needs = (A::Needs, B::Needs);
    type NeedsMut = '''+kind+''';
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { '''+body+''' }
}
'''
M='use std::perm::{Fungible, Merged};'
JM=J.replace('use std::perm::Fungible;',M)
SEAL='''
use std::perm::Fungible;

#[derive(Phantom, Fungible, !Discard)]
pub struct Seal { _seal: () }
pub struct Guard { slot: u32 }
impl Drop for Guard {
    type Needs = ();
    type NeedsMut = ();
    type Gives = Seal;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let seal = Seal { _seal: () }; }
}
'''
AR='''
use std::alloc::{Arena, ArenaKey};
'''
TWICE='''
use std::ops::abort;
use std::perm::Merged;

fn fill<k: ArenaKey>() needs(&mut Arena<k, Malloc>, &Heap) {}
fn calm<k: ArenaKey>() needs(a: &Arena<k, Malloc>, @(a.live() === 0)) {}
'''
LOG='''
pub struct Log { lines: Vec<u8, Malloc>, id: u32 }
impl Drop for Log {
    type Needs = ();
    type NeedsMut = Malloc;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''
CUR='''
use std::lifetime::{Alive, Lifetime, Ref};

pub struct Cursor<k: Lifetime> { at: Ref<k, u32> }
impl<k: Lifetime> Drop for Cursor<k> {
    type Needs = Alive<k>;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''
STEP='''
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
SHELF='''
pub struct Shelf<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<Gives = ()>> Drop for Shelf<T> {
    type Needs = T::Needs;
    type NeedsMut = T::NeedsMut;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''
P='permission-modes'; D='drop-contracts'
C=[
# ---- tuples
(P,"mut-tuple-from-parts","accept","Is a mutable tuple of permissions found from separate permissions?","perm.tuple.parts",J+CA+'''
fn both() needs(&mut (Journal, Cache)) {}
pub fn client() needs(&mut Journal, &mut Cache) { both(); }
'''),
(P,"mut-tuple-one-for-two","reject","May one permission serve two components of a mutable tuple?","perm.tuple.parts",J+'''
fn twice() needs(&mut (Journal, Journal)) {}
pub fn client() needs(&mut Journal) { twice(); }
''',"needs two permissions of type `Journal`"),
(P,"mut-tuple-abstract-forwarded","accept","Is an abstract component of a mutable tuple discharged by the same type held by the caller?","perm.tuple.parts",'''
use std::perm::Fungible;
'''+SRC+zip('(A::NeedsMut, B::NeedsMut)')),
(P,"shared-and-mut-collide","reject","May one permission serve a shared entry and a part of a mutable tuple in one call?","perm.tuple.parts",J+CA+'''
fn mixed() needs(&Journal, &mut (Journal, Cache)) {}
pub fn client() needs(&mut Journal, &mut Cache) { mixed(); }
''',"needs two permissions of type `Journal`"),
(P,"nested-empty-tuple-asks-nothing","accept","Does an entry of tuples with nothing in them ask for nothing?","perm.tuple.parts",'''
use std::perm::Fungible;
'''+SRC+'''
pub struct Zeros {}
impl Source for Zeros {
    type Needs = ((), ());
    type NeedsMut = ();
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { 0 }
}
fn two<S: Source>(s: &mut S) -> u32 needs(&S::Needs, &mut S::NeedsMut) { s.next().wrapping_add(s.next()) }
pub fn client() -> u32 { let mut z = Zeros {}; two(&mut z) }
'''),
(P,"nested-empty-tuple-is-not-unit","reject","Is a tuple of two empty tuples the type `()`?","perm.tuple.parts",'''
use std::perm::Fungible;
'''+SRC+'''
pub struct Zeros {}
impl Source for Zeros {
    type Needs = ((), ());
    type NeedsMut = ();
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { 0 }
}
fn keep<S: Source<Needs = ()>>(s: S) {}
pub fn client() { keep(Zeros {}); }
''',"Needs"),
(P,"tuples-of-other-parts","reject","Are two tuples of permissions with different parts different types?","perm.tuple.parts",J+SRC+'''
pub struct Reader {}
impl Source for Reader {
    type Needs = ((), Journal);
    type NeedsMut = ();
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { 0 }
}
fn keep<S: Source<Needs = ()>>(s: S) {}
pub fn client() { keep(Reader {}); }
''',"Needs"),
# ---- Merged
(P,"merged-one-for-two","accept","Does one permission serve both sides of a `Merged`?","perm.merged core.check.merged",JM+'''
fn either() needs(&mut Merged<Journal, Journal>) {}
pub fn client() needs(&mut Journal) { either(); }
'''),
(P,"merged-both-needed","reject","Does a `Merged` of two different permissions need both of them?","perm.merged",JM+CA+'''
fn either() needs(&mut Merged<Journal, Cache>) {}
pub fn client() needs(&mut Journal) { either(); }
''',"Cache"),
(P,"merged-serves-one-other-entry","reject","May a permission that serves a `Merged` serve another entry of the same call?","perm.merged",JM+'''
fn mixed() needs(&mut Merged<Journal, Journal>, &mut Journal) {}
pub fn client() needs(&mut Journal) { mixed(); }
''',"needs two permissions of type `Journal`"),
(P,"merged-two-of-one-side","reject","Does a `Merged` ask for a permission as often as one of its sides does?","perm.merged",JM+'''
fn two() needs(&mut Merged<(Journal, Journal), Journal>) {}
pub fn client() needs(&mut Journal) { two(); }
''',"needs two permissions of type `Journal`"),
(P,"merged-one-side-at-a-time","accept","May a body use one side of a `Merged` after the other?","perm.merged core.check.merged",JM+CA+'''
fn write() needs(&mut Journal) {}
fn clear() needs(&mut Cache) {}
pub fn each() needs(&mut Merged<Journal, Cache>) { write(); clear(); write(); }
'''),
(P,"merged-both-sides-at-once","reject","May a body lend both sides of a `Merged` to one call?","perm.merged core.check.merged",JM+CA+'''
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Merged<Journal, Cache>) { both(); }
''',"one side"),
(P,"merged-parts-of-one-side","accept","May one call use two parts of one side of a `Merged`?","perm.merged",JM+CA+'''
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Merged<(Journal, Cache), Journal>) { both(); }
'''),
(P,"merged-lent-on","accept","May a body lend the sides of a `Merged` to another `Merged`, in another order?","perm.merged core.check.merged",JM+'''
fn inner<A: ?Discard + Fungible, B: ?Discard + Fungible>() needs(&mut Merged<B, Merged<A, B>>) {}
pub fn outer<A: ?Discard + Fungible, B: ?Discard + Fungible>() needs(&mut Merged<A, B>) { inner<A, B>(); }
'''),
(P,"merged-shared-both","accept","May a body use both sides of a `Merged` at once when it is borrowed shared?","perm.merged",JM+CA+'''
fn read_both() needs(&Journal, &Cache) {}
pub fn look() needs(&Merged<Journal, Cache>) { read_both(); }
'''),
(P,"merged-by-value","reject","May a function take a `Merged` by value?","perm.merged",JM+CA+'''
pub fn keep() needs(Merged<Journal, Cache>) {}
''',"`Merged`"),
(P,"merged-with-nothing","accept","Does an empty side of a `Merged` ask for nothing?","perm.merged",JM+SRC+CO+'''
pub struct Wrap { inner: Counter }
impl Source for Wrap {
    type Needs = ();
    type NeedsMut = Merged<(), Journal>;
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { self.inner.next() }
}
pub fn client() -> u32 needs(&mut Journal) { let mut w = Wrap { inner: Counter { n: 0 } }; w.next() }
'''),
(P,"merged-written-out","accept","May a call write the two sides of a `Merged` in its list?","perm.merged",JM+CA+'''
fn either() needs(&mut Merged<Journal, Cache>) {}
pub fn client() needs(j: &mut Journal, c: &mut Cache) { either() # (Merged(&mut j, &mut c)); }
'''),
(P,"merged-fact-lost","reject","Is what was known of one side still known after the other side was lent?","core.check.merged perm.merged",TWICE+'''
pub fn go<k: ArenaKey>() needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, h: &Heap, &Abort) {
    if !m.left.is_unused() { abort() }
    fill() # (&mut m.right, &h);
    calm() # (&m.left, _);
}
''',"live"),
(P,"merged-fact-kept","accept","Is what was known of one side still known while nothing is written?","core.check.merged perm.merged",TWICE+'''
pub fn go<k: ArenaKey>() needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, &Abort) {
    if !m.left.is_unused() { abort() }
    calm() # (&m.left, _);
}
'''),
(P,"merged-fact-lost-at-a-join","reject","Does lending one side of a `Merged` in a branch keep what was known of the other after the branches meet?","core.check.merged perm.merged",TWICE+'''
pub fn go<k: ArenaKey>(c: bool) needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, h: &Heap, &Abort) {
    if !m.left.is_unused() { abort() }
    if c { fill() # (&mut m.right, &h); }
    calm() # (&m.left, _);
}
''',"live"),
(P,"merged-first-side-lacks-a-part","accept","Does a call that needs two parts take them from the side that has both, although an earlier side has one of them?","perm.merged",JM+CA+'''
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Merged<Journal, (Journal, Cache)>) { both(); }
'''),
(P,"merged-parameter","accept","May a parameter borrow a `Merged`, and one place serve as both sides?","perm.merged core.check.merged",JM+'''
fn write() needs(&mut Journal) {}
fn either(m: &mut Merged<Journal, Journal>) { write() # (&mut m.left); write() # (&mut m.right); }
pub fn client() needs(j: &mut Journal) { either(Merged(&mut j, &mut j)); }
'''),
(P,"merged-held-outside-too","accept","Is a permission that the body holds outside a `Merged` found there first?","perm.merged",JM+CA+'''
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Journal, &mut Merged<Journal, Cache>) { both(); }
'''),
(P,"merged-as-type-argument","reject","May a `Merged` be given for a type parameter?","perm.merged",JM+'''
fn with<N: ?Discard + Fungible>() needs(&mut N) {}
pub fn client() needs(&mut Journal) { with<Merged<Journal, Journal>>(); }
''',"unsized"),
(P,"merged-field","reject","May a field have the type `Merged`?","perm.merged",JM+CA+'''
pub struct Store { both: Merged<Journal, Cache> }
''',"`Merged`"),
# ---- traits
(P,"iterator-mutates","accept","May an implementation borrow a permission mutably through NeedsMut, and a generic caller pass it on twice?","gen.trait.perm.modes",J+SRC+CO+'''
fn two<S: Source>(s: &mut S) -> u32 needs(&S::Needs, &mut S::NeedsMut) { s.next().wrapping_add(s.next()) }
pub fn client() -> u32 needs(&mut Journal) { let mut c = Counter { n: 0 }; two(&mut c) }
'''),
(P,"adapter-parts-share","accept","May two parts that borrow one permission mutably be combined with `Merged`?","gen.trait.perm.modes perm.merged",JM+SRC+CO+zip('Merged<A::NeedsMut, B::NeedsMut>')+'''
pub fn client() -> u32 needs(&mut Journal) {
    let mut p = Pair { a: Counter { n: 0 }, b: Counter { n: 0 } };
    p.next()
}
'''),
(P,"adapter-parts-collide","reject","Does an adapter that combines its parts with a tuple ask for one permission twice?","gen.trait.perm.modes perm.tuple.parts",J+SRC+CO+zip('(A::NeedsMut, B::NeedsMut)')+'''
pub fn client() -> u32 needs(&mut Journal) {
    let mut p = Pair { a: Counter { n: 0 }, b: Counter { n: 0 } };
    p.next()
}
''',"needs two permissions of type `Journal`"),
(P,"closure-borrows-mut","accept","May a closure borrow a permission mutably through the trait it implements?","gen.trait.perm.modes",J+'''
pub trait Step {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn step(&self, x: u32) -> u32 needs(&Needs, &mut NeedsMut);
}
fn twice<F: Step>(f: F) -> u32 needs(&F::Needs, &mut F::NeedsMut) { f.step(1).wrapping_add(f.step(2)) }
fn note() needs(&mut Journal) {}
pub fn client() -> u32 needs(&mut Journal) { twice(|x| needs(&mut Journal) { note(); x }) }
'''),
(P,"for-each-and-iterator-one-permission","reject","May a closure passed for a closure type borrow what the iterator borrows in the same call?","gen.trait.perm.modes",J+SRC+CO+'''
fn note() needs(&mut Journal) {}
fn each<S: Source>(mut s: S, f: |u32|) needs(&S::Needs, &mut S::NeedsMut) { f(s.next()) }
pub fn client() needs(&mut Journal) { each(Counter { n: 0 }, |x| needs(&mut Journal) { note(); }) }
''',"needs two permissions of type `Journal`"),
(P,"loop-and-iterator-one-permission","accept","May the body of a loop use the permission that the iterator borrows for each step?","gen.trait.perm.modes",J+'''
use std::iter::Iterator;
use std::logical::ModelOf;

pub struct Rows { left: usize }
impl Iterator for Rows {
    type Item = usize;
    type Needs = ();
    type NeedsMut = Journal;
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<usize>>, a: ModelOf<Self>) -> Prop { True }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { True }
    logic fn within_start(o: ModelOf<Self>) -> @(True) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<usize>>,
        a: ModelOf<Self>, w: @(True), s: @(True)) -> @(True) { _ }
    fn next(&mut self) -> (item: Option<usize>) needs(&Needs, &mut NeedsMut)
        gives(@(unfold!(Self::step(self, item, final!(self)))))
    {
        if self.left == 0 { return None; }
        self.left = self.left - 1;
        Some(self.left)
    }
}
fn note() needs(&mut Journal) {}
pub fn client(rows: Rows) needs(&mut Journal) { for x in rows { note(); } }
'''),
(P,"closure-reads-what-the-iterator-changes","accept","May a stored closure that only reads a permission list it with `&mut`, and share it with a part that changes it?","gen.trait.perm.modes perm.merged",JM+SRC+CO+STEP+'''
fn peek() -> u32 needs(&Journal) { 0 }
pub fn client() -> u32 needs(&mut Journal) { feed(Counter { n: 0 }, |x| needs(&mut Journal) { x.wrapping_add(peek()) }) }
'''),
(P,"closure-shares-what-the-iterator-changes","reject","May a stored closure list a permission with `&` that the other part borrows with `&mut`?","gen.trait.perm.modes perm.merged",JM+SRC+CO+STEP+'''
fn peek() -> u32 needs(&Journal) { 0 }
pub fn client() -> u32 needs(&mut Journal) { feed(Counter { n: 0 }, |x| needs(&Journal) { x.wrapping_add(peek()) }) }
''',"needs two permissions of type `Journal`"),
(P,"generic-omits-mut","reject","Must a generic caller hold the NeedsMut of the trait it calls?","gen.trait.perm.modes",'''
use std::perm::Fungible;
'''+SRC+'''
pub fn two<S: Source>(s: &mut S) -> u32 needs(&S::Needs) { s.next().wrapping_add(s.next()) }
''',"needs `&mut S::NeedsMut`"),
(P,"needs-mut-by-value","reject","May generic code take a permission of a type that the implementation chooses by value?","gen.trait.perm.modes perm.merged",'''
use std::perm::Fungible;
'''+SRC+'''
pub fn keep<S: Source>(s: &S, n: S::NeedsMut) {}
''',"unsized"),
(P,"needs-mut-as-type-argument","reject","May generic code give a type that the implementation chooses for its permissions to a type parameter?","gen.trait.perm.modes perm.merged",'''
use std::perm::Fungible;
'''+SRC+'''
fn swap<N: ?Discard>(a: &mut N, b: &mut N) {}
pub fn mix<S: Source>(s: &S, a: &mut S::NeedsMut, b: &mut S::NeedsMut) { swap(&mut a, &mut b); }
''',"unsized"),
(P,"impl-omits-entry","reject","May an implementation leave out an entry whose type is ()?","gen.trait.perm.modes",J+SRC+CO.replace('needs(&Needs, &mut NeedsMut)','needs(&mut NeedsMut)'),"does not match the contract of `Source::next`"),
# ---- drop
(D,"file-dropped","accept","Is a value dropped at a scope end and on an early return where its needs are borrowed?","values.drop.contract values.drop.call",FI+'''
pub fn touch(early: bool) needs(&Globals, &Abort) {
    let f = open();
    if early { return; }
}
'''),
(D,"need-not-held","reject","Is a function rejected when a value is dropped where a need of its drop is not in scope?","values.drop.call",FI+'''
pub fn sneaky(f: File) needs(&Abort) {}
''',"is dropped here and its `drop` needs `&Globals`"),
(D,"mut-need-held","accept","Is a value whose drop borrows a permission mutably dropped where that permission is held?","values.drop.contract values.drop.call",J+EN+'''
pub fn note(e: Entry) needs(&mut Journal) {}
'''),
(D,"mut-need-shared-held","reject","Is a shared borrow enough where a drop borrows mutably?","values.drop.call",J+EN+'''
pub fn note(e: Entry) needs(&Journal) {}
''',"is dropped here and its `drop` needs `&mut Journal`"),
(D,"overwrite-needs","reject","Does an assignment that drops the old value need what its drop needs?","values.drop.call",J+EN+'''
pub fn replace(e: &mut Entry, other: Entry) { e = other; }
''',"is dropped here and its `drop` needs `&mut Journal`"),
(D,"gives-not-restated","reject","Must a Drop implementation restate what its drop gives?","values.drop.contract",SEAL.replace(' gives(Gives) { let',' { let'),"does not match the contract of `Drop::drop`"),
(D,"drop-by-name","reject","May drop be called by name?","values.drop.contract",'''
pub struct Tmp { fd: i32 }
impl Drop for Tmp {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
pub fn client(t: Tmp) { let mut t = t; t.drop(); }
''',"`drop` is not called by name"),
(D,"guard-gives","accept","Does what a parameter's drop gives at the end of a body count as what the function gives?","values.drop.call values.drop.before-gives",SEAL+'''
pub fn unlock(g: Guard) gives(Seal) {}
'''),
(D,"given-permission-serves-the-drops","accept","May a function's drops still borrow a permission that the function gives, and does it leave whole?","values.drop.before-gives values.drop.order",AR+'''
pub fn back(m: Malloc) -> u32 gives(Malloc) { 1 }
pub fn end<k: ArenaKey>(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) gives(Arena<k, Malloc>) {}
'''),
(D,"given-permission-changed-by-a-drop","reject","Does a function still know of a permission that it gives what a drop at its end may have changed?","values.drop.before-gives",AR+'''
use std::ops::abort;

pub fn end<k: ArenaKey>(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) needs(&Abort)
    gives(a: Arena<k, Malloc>, @(a.live() === 0)) { if !a.is_unused() { abort() } }
''',"live"),
(D,"linear-gives-abandoned","reject","Must what a drop gives be consumed if it is linear?","values.drop.call",SEAL+'''
pub fn unlock(g: Guard) {}
''',"Seal"),
(D,"generic-gives-abandoned","reject","Must generic code consume what a drop gives when the bound does not say it is nothing?","values.drop.call",'''
pub fn let_go<T: ?Discard + Drop>(x: T) needs(&T::Needs, &mut T::NeedsMut) {}
''',"gives `T::Gives`, which may be linear"),
(D,"lifetime-ended","reject","Must a borrowing value be dropped while its lifetime is alive?","values.drop.call",'''
use std::lifetime::{Alive, Lifetime, Ref};

pub struct Cursor<k: Lifetime> { at: Ref<k, u32> }
impl<k: Lifetime> Drop for Cursor<k> {
    type Needs = Alive<k>;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
pub fn alive<k: Lifetime>(c: Cursor<k>) needs(&Alive<k>) {}
pub fn late<k: Lifetime>(c: Cursor<k>) {}
''',"is dropped here and its `drop` needs `&Alive<k>`"),
(D,"permission-bound-later","accept","Is a permission bound after a value still found when the value is dropped at the end of the scope?","values.drop.order",J+EN+'''
fn journal() -> Journal { Journal { _seal: () } }
pub fn client() { let e = Entry { n: 0 }; let mut j = journal(); }
'''),
(D,"need-given-away","reject","Is a drop at the end of a scope rejected when the permission it borrows was consumed before?","values.drop.order values.drop.call",J+EN+'''
fn journal() -> Journal { Journal { _seal: () } }
fn close(j: Journal) {}
pub fn client() { let e = Entry { n: 0 }; let j = journal(); close(j); }
''',"is dropped here and its `drop` needs `&mut Journal`"),
(D,"using-block-local","accept","Is a value that a `using` block holds dropped before the block's permission is taken?","values.drop.order",CUR+'''
pub fn look(n: &u32) -> u32 {
    using n.lend() as r {
        let c = Cursor { at: r };
        1
    }
}
'''),
(D,"supplied-drop-taken-apart","accept","May a value whose `drop` the compiler supplies be matched by value and taken apart?","values.drop.contract",'''
#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }

pub fn or_else(m: Option<Vec<u8, Malloc>>, other: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) {
    match m { Some(v) => v, None => other }
}
pub fn first(pair: (Vec<u8, Malloc>, u32)) -> Vec<u8, Malloc> { let (v, n) = pair; v }
pub fn name(t: Tree) -> Vec<u8, Malloc> needs(&mut Malloc) { t.name }
'''),
(D,"rest-of-an-open-value","reject","Is what is left of a value that was taken apart dropped where its needs are not held?","values.drop.contract values.drop.call",'''
#[derive(Drop)]
pub struct Table<k: ArenaKey> { name: Vec<u8, Malloc>, rows: Vec<u8, Arena<k, Malloc>> }
pub fn name<k: ArenaKey>(t: Table<k>) -> Vec<u8, Malloc> needs(&mut Malloc) { t.name }
''',"is dropped here and its `drop` needs `&mut Arena"),
(D,"own-drop-taken-apart","reject","May a value whose type has a `drop` of its own be taken apart?","values.drop.contract",LOG+'''
pub fn lines(l: Log) -> Vec<u8, Malloc> needs(&mut Malloc) { l.lines }
''',"moved out"),
(D,"taken-apart-where-no-drop-applies","accept","May generic code take a value apart where the type's own `drop` does not apply?","values.drop.param values.drop.contract",'''
'''+SHELF+'''
pub fn into_item<T: ?Discard>(s: Shelf<T>) -> T { let Shelf { item } = s; item }
'''),
(D,"not-taken-apart-where-the-drop-applies","reject","May generic code take a value apart where a bound makes the type's own `drop` apply?","values.drop.param values.drop.contract",'''
'''+SHELF+'''
pub fn into_item<T: ?Discard + Drop<Gives = ()>>(s: Shelf<T>) -> T { let Shelf { item } = s; item }
''',"moved out"),
# ---- Discard
(D,"unmarked-parameter-needs-nothing","accept","Does dropping a value of an unmarked type parameter need nothing, on its own and inside a container?","values.drop.discard mem.containers.drop perm.tuple.parts",'''
pub fn forget<T>(x: T) {}
pub fn none<T>(o: Option<T>) {}
pub fn all<T>(v: Vec<T, Malloc>) needs(&mut Malloc) {}
'''),
(D,"instance-passed-by-is-linear","reject","Is an instance to which the type's `Drop` does not apply linear, even if all its fields are `Discard`?","values.drop.discard values.drop.param",'''
#[derive(!Discard)]
pub struct Ticket { id: u32 }
pub struct Socket<T: ?Discard> { fd: i32, peer: Ptr<T> }
impl<T: ?Discard + Drop<Gives = ()>> Drop for Socket<T> {
    type Needs = Globals;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
pub fn lose(s: Socket<Ticket>) {}
''',"cannot be discarded"),
(D,"trait-value-dropped","accept","Is a boxed trait value dropped where its allocator is?","values.drop.discard",'''
pub trait Shape { fn area(&self) -> u32; }
pub fn one(b: Any<|S: Shape| -> Box<S, Malloc>>) needs(&mut Malloc) {}
pub fn all(v: Vec<Any<|S: Shape| -> Box<S, Malloc>>, Malloc>) needs(&mut Malloc) {}
'''),
(D,"trait-value-hidden-needs","reject","Is a trait value linear if what its hidden type's drop needs is hidden?","values.drop.discard",'''
pub fn lose(b: Any<|S: ?Discard + Drop<Gives = ()>| -> Box<S, Malloc>>) needs(&mut Malloc) {}
''',"cannot be discarded"),
(D,"trait-value-hidden-lifetime","reject","Is a trait value linear if its drop needs a lifetime that it hides?","values.drop.discard",CUR+'''
pub fn lose(c: Any<|k: Lifetime| -> Cursor<k>>) {}
''',"cannot be discarded"),
(D,"empty-drop-is-discard","accept","Is a type whose drop needs and gives nothing Discard?","values.drop.discard",'''
pub struct Tmp { fd: i32 }
impl Drop for Tmp {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
fn forget<T>(x: T) {}
pub fn client(t: Tmp) { forget(t); }
'''),
(D,"discard-meets-drop-bound","accept","Does a Discard type with no implementation satisfy the bound Drop?","values.drop.discard",'''
pub fn let_go<T: ?Discard + Drop<Gives = ()>>(x: T) needs(&T::Needs, &mut T::NeedsMut) {}
pub fn client() { let_go(5u32); }
'''),
(D,"file-as-discard-argument","reject","May a type whose drop needs a root instantiate an unmarked type parameter?","values.drop.discard",FI+'''
fn forget<T>(x: T) {}
pub fn client(f: File) needs(&Globals, &Abort) { forget(f); }
''',"`File` is not `Discard`"),
(D,"tuple-of-file","reject","Is a tuple with a component that is not Discard itself not Discard?","values.drop.discard",FI+'''
fn forget<T>(x: T) {}
pub fn client(f: File) needs(&Globals, &Abort) { forget((f, 0u32)); }
''',"`(File, u32)` is not `Discard`"),
(D,"malloc-vector-as-discard","reject","May an unmarked type parameter be a vector over `Malloc`?","values.drop.discard mem.containers.drop",'''
fn first<T>(a: T, b: T) -> T { a }
pub fn client(v: Vec<u8, Malloc>, w: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) { first(v, w) }
''',"is not `Discard`"),
(D,"tuple-dropped","accept","Are a tuple and an array dropped where what their components need is held?","values.drop.discard values.drop.call",J+EN+'''
pub fn pair(p: (Entry, u32)) needs(&mut Journal) {}
pub fn both(p: [Entry; 2]) needs(&mut Journal) {}
'''),
(D,"tuple-of-linear","reject","Is a tuple with a linear component linear?","values.drop.discard",SEAL+'''
pub fn lose(p: (Seal, u32)) {}
''',"cannot be discarded"),
(D,"closure-dropped","accept","Is a closure dropped where what its captures need is held?","values.drop.discard",J+EN+'''
pub fn client(e: Entry) needs(&mut Journal) { let f = [e] || e.n; }
'''),
(D,"closure-capture-not-held","reject","Is a closure rejected where what a capture's drop needs is not held?","values.drop.discard values.drop.call",J+EN+'''
pub fn client(e: Entry) { let f = [e] || e.n; }
''',"is dropped here and its `drop` needs `&mut Journal`"),
# ---- fields, derive
(D,"field-not-declared","reject","Must a struct with a field that is not Discard say what it is?","values.drop.fields",FI+'''
pub struct Session { f: File, id: u32 }
''',"has a field that is not `Discard`"),
(D,"written-drop-covers-field","accept","Does a written drop that borrows what its field's drop needs drop the field at the end of its body?","values.drop.fields",FI+'''
pub struct Session { f: File, id: u32 }
impl Drop for Session {
    type Needs = (Globals, Abort);
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''),
(D,"written-drop-misses-field","reject","Is a written drop rejected when it does not borrow what a remaining field's drop needs?","values.drop.fields",FI+'''
pub struct Session { f: File, id: u32 }
impl Drop for Session {
    type Needs = Abort;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
''',"is dropped here and its `drop` needs `&Globals`"),
(D,"enum-own-drop","accept","May an enum's own `drop` match on the value and use up a linear payload?","values.drop.fields",'''
#[derive(!Discard)]
pub struct Ticket { id: u32 }
fn retire(t: Ticket) { let Ticket { id } = t; }

pub enum Seat { Taken(Ticket), Free }
impl Drop for Seat {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        match self { Seat::Taken(t) => retire(t), Seat::Free => {} }
    }
}
'''),
(D,"derived-option","accept","Does a derived Drop on a generic enum need what its parameter's drop needs?","values.drop.derive",FI+'''
#[derive(Drop)]
pub enum Maybe<T: ?Discard> { Some(T), None }
pub fn client() needs(&Globals, &Abort) { let m: Maybe<File> = Maybe::Some(open()); }
'''),
(D,"derive-forwards-mut","accept","Does a derived Drop borrow mutably what its field's drop borrows mutably?","values.drop.derive",J+EN+'''
#[derive(Drop)]
pub struct Page { e: Entry }
pub fn turn(p: Page) needs(&mut Journal) {}
'''),
(D,"derive-same-type-fields","accept","Do two fields of one type make a derived Drop need their permission once?","values.drop.derive",J+EN+'''
#[derive(Drop)]
pub struct Spread { left: Entry, right: Entry }
pub fn close(s: Spread) needs(&mut Journal) {}
'''),
(D,"derive-other-type-fields","accept","Do two fields of different types whose drops borrow one permission make a derived Drop need it once?","values.drop.derive perm.merged",J+EN+EN.replace('Entry','Header')+'''
#[derive(Drop)]
pub struct Page { head: Header, body: Entry }
pub fn close(p: Page) needs(&mut Journal) {}
'''),
(D,"derive-part-of-the-others-needs","accept","Is a derived Drop accepted when one field needs a part of what the next one needs?","values.drop.derive perm.merged",J+CA+EN+'''
pub struct Index { n: u32 }
impl Drop for Index {
    type Needs = ();
    type NeedsMut = (Journal, Cache);
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
#[derive(Drop)]
pub struct Page { body: Entry, index: Index }
pub fn close(p: Page) needs(&mut Journal, &mut Cache) {}
'''),
(D,"derive-shared-and-mut","accept","Does a derived Drop ask once for a permission that one field's drop borrows with `&` and the other's with `&mut`?","values.drop.derive values.drop.call",J+EN+'''
pub struct Reader { n: u32 }
impl Drop for Reader {
    type Needs = Journal;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
#[derive(Drop)]
pub struct Page { from: Reader, body: Entry }
pub fn close(p: Page) needs(&mut Journal) {}
'''),
(D,"derive-lists-a-type-once","accept","Does a derived Drop list each type once, whatever the fields are?","values.drop.derive",'''
#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc>, next: Option<Box<Tree, Malloc>> }
fn with_malloc<T: ?Discard + Drop<NeedsMut = Malloc, Gives = ()>>(x: T) needs(&T::Needs, &mut Malloc) {}
pub fn cut(t: Tree) needs(&mut Malloc) { with_malloc(t); }
'''),
(D,"derive-needs-name-a-field","reject","May a derived Drop need a permission whose type mentions another field?","values.drop.derive",AR+'''
#[derive(Drop)]
pub struct Own { k: ArenaKey, v: Vec<u8, Arena<k, Malloc>> }
''',"mentions the field `k`"),
(D,"derive-linear-gives","reject","Is a derived Drop rejected when what a field's drop gives is linear?","values.drop.derive",SEAL+'''
#[derive(Drop)]
pub struct Vault { g: Guard }
''',"gives `Seal`, which is linear"),
(D,"derive-over-an-arena","accept","Is a struct with a derived Drop dropped where the arena of its vector is?","values.drop.derive mem.containers.drop",AR+'''
#[derive(Drop)]
pub struct Table<T: ?Discard, A: ?Discard + Allocator> { rows: Vec<T, A> }
pub fn close<k: ArenaKey>(t: Table<u32, Arena<k, Malloc>>) needs(&mut Arena<k, Malloc>) {}
'''),
(D,"derive-recursive","accept","May a type that contains itself through a vector derive its Drop?","values.drop.derive mem.containers.drop",'''
#[derive(Drop)]
pub struct Tree { value: u32, kids: Vec<Tree, Malloc> }
pub fn cut(t: Tree) needs(&mut Malloc) {}
'''),
(D,"derive-mutually-recursive","accept","May types that contain each other derive their Drop?","values.drop.derive",'''
#[derive(Drop)]
pub struct Block { body: Vec<Stmt, Malloc> }
#[derive(Drop)]
pub enum Stmt { Do(Block), Stop }
pub fn cut(b: Block, s: Stmt) needs(&mut Malloc) {}
'''),
(D,"derive-linear-field","reject","Is a derived Drop rejected when a field is linear?","values.drop.derive",SEAL+'''
#[derive(Drop)]
pub struct Vault { seal: Seal }
''',"cannot be discarded"),
(D,"recursive-written-drop","accept","May a type that contains itself in an arena write its Drop?","values.drop.fields mem.containers.drop perm.merged",AR+'''
pub struct Tree<k: ArenaKey> { kids: Vec<Tree<k>, Arena<k, Malloc>> }
impl<k: ArenaKey> Drop for Tree<k> {
    type Needs = ();
    type NeedsMut = Arena<k, Malloc>;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''),
# ---- params
(D,"generic-drop-bound","accept","May generic code let a value go where the needs of its Drop bound are held and its drop gives nothing?","values.drop.param",'''
pub fn let_go<T: ?Discard + Drop<Gives = ()>>(x: T) needs(&T::Needs, &mut T::NeedsMut) {}

pub struct Shelf<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<Gives = ()>> Drop for Shelf<T> {
    type Needs = T::Needs;
    type NeedsMut = T::NeedsMut;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''),
(D,"generic-without-needs","reject","Is a value of a Drop-bounded parameter linear where its needs are not held?","values.drop.param",'''
pub fn let_go<T: ?Discard + Drop<Gives = ()>>(x: T) {}
''',"is dropped here and its `drop` needs `&T::Needs`"),
(D,"conditional-impl-linear","reject","Is an instance of a generic type linear where its conditional Drop does not apply?","values.drop.param",'''
#[derive(!Discard)]
pub struct Ticket { id: u32 }
pub struct Shelf<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<Gives = ()>> Drop for Shelf<T> {
    type Needs = T::Needs;
    type NeedsMut = T::NeedsMut;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
pub fn lose(s: Shelf<Ticket>) {}
''',"cannot be discarded"),
(D,"impl-bound-equality","reject","May a Drop implementation constrain what a parameter's drop needs?","values.drop.param",'''
pub struct Logged<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<NeedsMut = (), Gives = ()>> Drop for Logged<T> {
    type Needs = T::Needs;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
''',"may constrain only `Gives`"),
(D,"impl-adds-other-bound","reject","May a Drop implementation add a bound other than Drop?","values.drop.param",'''
pub trait Named { fn name(&self) -> u32; }
pub struct Shelf<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<Gives = ()> + Named> Drop for Shelf<T> {
    type Needs = T::Needs;
    type NeedsMut = T::NeedsMut;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
''',"adds the bound `Named`"),
# ---- containers
(D,"vector-over-any-allocator","accept","May generic code drop a vector over any allocator where it lists what that needs?","mem.containers.drop values.drop.param",'''
fn first<T: ?Discard + Drop<Gives = ()>>(a: T, b: T) -> T needs(&T::Needs, &mut T::NeedsMut) { a }
pub fn plain(v: Vec<u8, Malloc>, w: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) { first(v, w) }
pub fn arena<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>, w: Vec<u8, Arena<k, Malloc>>) -> Vec<u8, Arena<k, Malloc>>
    needs(&mut Arena<k, Malloc>) { first(v, w) }
'''),
(D,"allocator-shares-an-arena","accept","May an allocator get its memory from an arena that others use too, by naming it in its NeedsMut?","mem.alloc.needs mem.containers.drop",SMALL+'''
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
(D,"vector-without-its-arena","reject","Is a vector dropped where its arena is not in scope?","mem.containers.drop",'''
pub fn lose<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>) needs(&mut Malloc) {}
''',"is dropped here and its `drop` needs `&mut Arena"),
(D,"box-of-file","accept","Does dropping a box need what the drop of its value needs?","mem.containers.drop",FI+'''
pub fn close(b: Box<File, Malloc>) needs(&Globals, &Abort, &mut Malloc) {}
'''),
(D,"arena-vectors-in-a-vector","accept","Does dropping a vector of vectors in one arena need the arena once?","mem.containers.drop perm.merged",AR+'''
pub fn close<k: ArenaKey>(v: Vec<Vec<u8, Arena<k, Malloc>>, Arena<k, Malloc>>) needs(&mut Arena<k, Malloc>) {}
'''),
(D,"arena-gone","reject","Is a vector in an arena dropped after the arena ended?","mem.containers.drop values.drop.order",'''
use std::alloc::Arena;
use std::ops::abort;

pub fn client() needs(&Heap, &Abort) {
    let (k, arena) = Arena::new(Malloc {});
    let mut arena = arena;
    let mut v: Vec<u8, Arena<k, Malloc>> = Vec::new();
    if !arena.is_unused() { abort() }
    let _pages = arena.finish();
}
''',"is dropped here and its `drop` needs `&mut Arena"),
(D,"arena-asked-after-the-drop","accept","Can an arena be ended after a vector in it was dropped?","mem.containers.drop",'''
use std::alloc::Arena;
use std::ops::abort;

pub fn client() needs(&Heap, &Abort) {
    let (k, arena) = Arena::new(Malloc {});
    let mut arena = arena;
    {
        let mut v: Vec<u8, Arena<k, Malloc>> = Vec::new();
        if v.push(7).is_err() { abort() }
    }
    if !arena.is_unused() { abort() }
    let _pages = arena.finish();
}
'''),
(D,"arena-not-asked","reject","Does a program know after a drop that nothing of its arena is lent?","mem.containers.drop",'''
use std::alloc::Arena;

pub fn client() needs(&Heap) {
    let (k, arena) = Arena::new(Malloc {});
    let mut arena = arena;
    { let v: Vec<u8, Arena<k, Malloc>> = Vec::new(); }
    let _pages = arena.finish();
}
''',"live"),
(D,"arena-vector-as-discard","reject","May an unmarked type parameter be a vector in an arena?","values.drop.discard mem.containers.drop",AR+'''
fn first<T>(a: T, b: T) -> T { a }
pub fn client<k: ArenaKey>(v: Vec<u8, Arena<k, Malloc>>, w: Vec<u8, Arena<k, Malloc>>) -> Vec<u8, Arena<k, Malloc>>
    needs(&mut Arena<k, Malloc>) { first(v, w) }
''',"is not `Discard`"),
(D,"vector-of-linear","reject","May a vector of linear elements be dropped?","mem.containers.drop",'''
#[derive(!Discard)]
pub struct Ticket { id: u32 }
pub fn lose(v: Vec<Ticket, Malloc>) needs(&mut Malloc) {}
''',"cannot be discarded"),
(D,"box-of-file-hidden","reject","May a box be dropped where the needs of its value's drop are not held?","mem.containers.drop",FI+'''
pub fn close(b: Box<File, Malloc>) needs(&mut Malloc) {}
''',"is dropped here and its `drop` needs `&Globals`"),
]
def imports(src):
    want=[n for n in ('Allocator','Arena','ArenaKey','Issuer','Malloc','Raw') if re.search(r'\b'+n+r'\b',re.sub(r'(?m)^use .*$','',src))]
    src=re.sub(r'(?m)^use std::alloc::.*\n','',src).strip('\n')
    if want:
        use='use std::alloc::'+(want[0] if len(want)==1 else '{'+', '.join(want)+'}')+';\n'
        src=use+('' if src.startswith('use ') else '\n')+src
    return src
def emit():
    try: un=set(open('/tmp/gen49/unparsed.txt').read().split())
    except FileNotFoundError: un=set()
    rows={}; seen=set()
    for t in (P,D):
        d=f'{ROOT}/{t}'; os.makedirs(d,exist_ok=True)
        for f in os.listdir(d): os.remove(f'{d}/{f}')
    for topic,name,verdict,q,rules,src,*err in C:
        src=imports(src)
        key=f'{topic}/{name}.{verdict}'; assert key not in seen,key; seen.add(key)
        assert (verdict=='reject')==bool(err),key
        c={"question":q,"spec":sorted(rules.split()),"rfc":"0049","issue":ISSUE,"entry":"app",
           "files":{"app/Proverb.toml":MAN,"app/main.prvb":src.strip('\n')+'\n'}}
        if key in un: c["unparsed"]={"app/main.prvb":"RFC 0049: the example uses syntax that is not parsed yet; this is paper source."}
        if err: c["error"]={"path":"app/main.prvb","contains":err[0]}
        open(f'{ROOT}/{key}.json','w').write(json.dumps(c,indent=2,ensure_ascii=False)+'\n')
        for r in rules.split(): rows.setdefault(r,[]).append(f'litmus-packages/{key}.json')
    return rows
if __name__=='__main__':
    R=emit(); json.dump(R,open('/tmp/gen49/rows.json','w'),indent=1)
    n=[c[2] for c in C]; print(len(C),n.count('accept'),n.count('reject'))
