p='/tmp/gen49/t49.py'; s=open(p).read()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
rep('''(P,"nested-empty-tuple-is-unit","accept","Is a tuple of permissions with nothing in it the type `()`?","perm.tuple.parts",\'\'\'''',
'''(P,"nested-empty-tuple-asks-nothing","accept","Does an entry of tuples with nothing in them ask for nothing?","perm.tuple.parts",\'\'\'
use std::perm::Fungible;
\'\'\'+SRC+\'\'\'
pub struct Zeros {}
impl Source for Zeros {
    type Needs = ((), ());
    type NeedsMut = ();
    fn next(&mut self) -> u32 needs(&Needs, &mut NeedsMut) { 0 }
}
fn two<S: Source>(s: &mut S) -> u32 needs(&S::Needs, &mut S::NeedsMut) { s.next().wrapping_add(s.next()) }
pub fn client() -> u32 { let mut z = Zeros {}; two(&mut z) }
\'\'\'),
(P,"nested-empty-tuple-is-not-unit","reject","Is a tuple of two empty tuples the type `()`?","perm.tuple.parts",\'\'\'''')
rep('''pub fn client() { keep(Zeros {}); }
\'\'\'),''','''pub fn client() { keep(Zeros {}); }
\'\'\',"Needs"),''')
rep('''"Is a `Merged` with an empty side the other side?"''','''"Does an empty side of a `Merged` ask for nothing?"''')
rep('''fn on_a_journal<S: Source<NeedsMut = Journal>>(s: S) {}
pub fn client() { on_a_journal(Wrap { inner: Counter { n: 0 } }); }''','''pub fn client() -> u32 needs(&mut Journal) { let mut w = Wrap { inner: Counter { n: 0 } }; w.next() }''')
# facts lost, on a type whose state is real
a=s.index('(P,"merged-fact-lost"'); b=s.index('# ---- traits')
s=s[:a]+'''(P,"merged-fact-lost","reject","Is what was known of one side still known after the other side was lent?","core.check.merged perm.merged",TWICE+\'\'\'
pub fn go<k: ArenaKey>() needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, h: &Heap, &Abort) {
    if !m.left.is_unused() { abort() }
    fill() # (&mut m.right, &h);
    calm() # (&m.left, _);
}
\'\'\',"live"),
(P,"merged-fact-kept","accept","Is what was known of one side still known while nothing is written?","core.check.merged perm.merged",TWICE+\'\'\'
pub fn go<k: ArenaKey>() needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, &Abort) {
    if !m.left.is_unused() { abort() }
    calm() # (&m.left, _);
}
\'\'\'),
(P,"merged-fact-lost-at-a-join","reject","Does lending one side of a `Merged` in a branch keep what was known of the other after the branches meet?","core.check.merged perm.merged",TWICE+\'\'\'
pub fn go<k: ArenaKey>(c: bool) needs(m: &mut Merged<Arena<k, Malloc>, Arena<k, Malloc>>, h: &Heap, &Abort) {
    if !m.left.is_unused() { abort() }
    if c { fill() # (&mut m.right, &h); }
    calm() # (&m.left, _);
}
\'\'\',"live"),
(P,"merged-first-side-lacks-a-part","accept","Does a call that needs two parts take them from the side that has both, although an earlier side has one of them?","perm.merged",JM+CA+\'\'\'
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Merged<Journal, (Journal, Cache)>) { both(); }
\'\'\'),
(P,"merged-parameter","accept","May a parameter borrow a `Merged`, and one place serve as both sides?","perm.merged core.check.merged",JM+\'\'\'
fn write() needs(&mut Journal) {}
fn either(m: &mut Merged<Journal, Journal>) { write() # (&mut m.left); write() # (&mut m.right); }
pub fn client() needs(j: &mut Journal) { either(Merged(&mut j, &mut j)); }
\'\'\'),
(P,"merged-field","reject","May a field have the type `Merged`?","perm.merged",JM+CA+\'\'\'
pub struct Store { both: Merged<Journal, Cache> }
\'\'\',"`Merged`"),
'''+s[b:]
rep("P='permission-modes'; D='drop-contracts'","""TWICE='''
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
P='permission-modes'; D='drop-contracts'""")
# drops
rep('''# ---- Discard
''','''(D,"using-block-local","accept","Is a value that a `using` block holds dropped before the block's permission is taken?","values.drop.order",CUR+\'\'\'
pub fn look(n: &u32) -> u32 {
    using n.lend() as r {
        let c = Cursor { at: r };
        1
    }
}
\'\'\'),
(D,"supplied-drop-taken-apart","accept","May a value whose `drop` the compiler supplies be matched by value and taken apart?","values.drop.contract",\'\'\'
#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }

pub fn or_else(m: Option<Vec<u8, Malloc>>, other: Vec<u8, Malloc>) -> Vec<u8, Malloc> needs(&mut Malloc) {
    match m { Some(v) => v, None => other }
}
pub fn first(pair: (Vec<u8, Malloc>, u32)) -> Vec<u8, Malloc> { let (v, n) = pair; v }
pub fn name(t: Tree) -> Vec<u8, Malloc> needs(&mut Malloc) { t.name }
\'\'\'),
(D,"rest-of-an-open-value","reject","Is what is left of a value that was taken apart dropped where its needs are not held?","values.drop.contract values.drop.call",\'\'\'
#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc> }
pub fn name<k: ArenaKey>(t: Tree) -> Vec<u8, Malloc> needs(&mut Arena<k, Malloc>) { t.name }
\'\'\',"is dropped here and its `drop` needs `&mut Malloc`"),
(D,"own-drop-taken-apart","reject","May a value whose type has a `drop` of its own be taken apart?","values.drop.contract",LOG+\'\'\'
pub fn lines(l: Log) -> Vec<u8, Malloc> needs(&mut Malloc) { l.lines }
\'\'\',"moved out"),
# ---- Discard
(D,"unmarked-parameter-needs-nothing","accept","Does dropping a value of an unmarked type parameter need nothing, on its own and inside a container?","values.drop.discard mem.containers.drop perm.tuple.parts",\'\'\'
pub fn forget<T>(x: T) {}
pub fn none<T>(o: Option<T>) {}
pub fn all<T>(v: Vec<T, Malloc>) needs(&mut Malloc) {}
\'\'\'),
(D,"instance-passed-by-is-linear","reject","Is an instance to which the type's `Drop` does not apply linear, even if all its fields are `Discard`?","values.drop.discard values.drop.param",\'\'\'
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
\'\'\',"cannot be discarded"),
(D,"trait-value-dropped","accept","Is a boxed trait value dropped where its allocator is?","values.drop.discard",\'\'\'
pub trait Shape { fn area(&self) -> u32; }
pub fn one(b: Any<|S: Shape| -> Box<S, Malloc>>) needs(&mut Malloc) {}
pub fn all(v: Vec<Any<|S: Shape| -> Box<S, Malloc>>, Malloc>) needs(&mut Malloc) {}
\'\'\'),
(D,"trait-value-hidden-needs","reject","Is a trait value linear if what its hidden type's drop needs is hidden?","values.drop.discard",\'\'\'
pub fn lose(b: Any<|S: ?Discard + Drop<Gives = ()>| -> Box<S, Malloc>>) needs(&mut Malloc) {}
\'\'\',"cannot be discarded"),
''')
rep('''(D,"derive-linear-gives"''','''(D,"derive-part-of-the-others-needs","accept","Is a derived Drop accepted when one field needs a part of what the next one needs?","values.drop.derive perm.merged",J+CA+EN+\'\'\'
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
\'\'\'),
(D,"derive-lists-a-type-once","accept","Does a derived Drop list each type once, whatever the fields are?","values.drop.derive",\'\'\'
#[derive(Drop)]
pub struct Tree { name: Vec<u8, Malloc>, kids: Vec<Tree, Malloc>, next: Option<Box<Tree, Malloc>> }
fn with_malloc<T: ?Discard + Drop<NeedsMut = Malloc, Gives = ()>>(x: T) needs(&T::Needs, &mut Malloc) {}
pub fn cut(t: Tree) needs(&mut Malloc) { with_malloc(t); }
\'\'\'),
(D,"derive-needs-name-a-field","reject","May a derived Drop need a permission whose type mentions another field?","values.drop.derive",AR+\'\'\'
#[derive(Drop)]
pub struct Own { k: ArenaKey, v: Vec<u8, Arena<k, Malloc>> }
\'\'\',"mentions the field `k`"),
(D,"derive-linear-gives"''')
open(p,'w').write(s)
