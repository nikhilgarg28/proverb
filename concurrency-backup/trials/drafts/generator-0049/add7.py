p='/tmp/gen49/t49.py'; s=open(p).read()
def before(anchor,new):
    global s
    assert s.count(anchor)==1,(s.count(anchor),anchor); s=s.replace(anchor,new+anchor)
before('(P,"merged-field","reject"', '''(P,"merged-held-outside-too","accept","Is a permission that the body holds outside a `Merged` found there first?","perm.merged",JM+CA+\'\'\'
fn both() needs(&mut Journal, &mut Cache) {}
pub fn each() needs(&mut Journal, &mut Merged<Journal, Cache>) { both(); }
\'\'\'),
(P,"merged-as-type-argument","reject","May a `Merged` be given for a type parameter?","perm.merged",JM+\'\'\'
fn with<N: ?Discard + Fungible>() needs(&mut N) {}
pub fn client() needs(&mut Journal) { with<Merged<Journal, Journal>>(); }
\'\'\',"unsized"),
''')
before('(P,"impl-omits-entry","reject"', '''(P,"needs-mut-by-value","reject","May generic code take a permission of a type that the implementation chooses by value?","gen.trait.perm.modes perm.merged",\'\'\'
use std::perm::Fungible;
\'\'\'+SRC+\'\'\'
pub fn keep<S: Source>(s: &S, n: S::NeedsMut) {}
\'\'\',"unsized"),
(P,"needs-mut-as-type-argument","reject","May generic code give a type that the implementation chooses for its permissions to a type parameter?","gen.trait.perm.modes perm.merged",\'\'\'
use std::perm::Fungible;
\'\'\'+SRC+\'\'\'
fn swap<N: ?Discard>(a: &mut N, b: &mut N) {}
pub fn mix<S: Source>(s: &S, a: &mut S::NeedsMut, b: &mut S::NeedsMut) { swap(&mut a, &mut b); }
\'\'\',"unsized"),
''')
before('(D,"linear-gives-abandoned","reject"', '''(D,"given-permission-serves-the-drops","accept","May a function's drops still borrow a permission that the function gives, and does it leave whole?","values.drop.before-gives values.drop.order",AR+\'\'\'
pub fn back(m: Malloc) -> u32 gives(Malloc) { 1 }
pub fn end<k: ArenaKey>(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) gives(Arena<k, Malloc>) {}
\'\'\'),
(D,"given-permission-changed-by-a-drop","reject","Does a function still know of a permission that it gives what a drop at its end may have changed?","values.drop.before-gives",AR+\'\'\'
use std::ops::abort;

pub fn end<k: ArenaKey>(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) needs(&Abort)
    gives(a: Arena<k, Malloc>, @(a.live() === 0)) { if !a.is_unused() { abort() } }
\'\'\',"live"),
''')
before('# ---- Discard\n', '''(D,"taken-apart-where-no-drop-applies","accept","May generic code take a value apart where the type's own `drop` does not apply?","values.drop.param values.drop.contract",\'\'\'
\'\'\'+SHELF+\'\'\'
pub fn into_item<T: ?Discard>(s: Shelf<T>) -> T { let Shelf { item } = s; item }
\'\'\'),
(D,"not-taken-apart-where-the-drop-applies","reject","May generic code take a value apart where a bound makes the type's own `drop` apply?","values.drop.param values.drop.contract",\'\'\'
\'\'\'+SHELF+\'\'\'
pub fn into_item<T: ?Discard + Drop<Gives = ()>>(s: Shelf<T>) -> T { let Shelf { item } = s; item }
\'\'\',"moved out"),
''')
before("P='permission-modes'; D='drop-contracts'", """SHELF='''
pub struct Shelf<T: ?Discard> { item: T }
impl<T: ?Discard + Drop<Gives = ()>> Drop for Shelf<T> {
    type Needs = T::Needs;
    type NeedsMut = T::NeedsMut;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
'''
""")
before('(D,"empty-drop-is-discard","accept"', '''(D,"trait-value-hidden-lifetime","reject","Is a trait value linear if its drop needs a lifetime that it hides?","values.drop.discard",CUR+\'\'\'
pub fn lose(c: Any<|k: Lifetime| -> Cursor<k>>) {}
\'\'\',"cannot be discarded"),
''')
before('(D,"derived-option","accept"', '''(D,"enum-own-drop","accept","May an enum's own `drop` match on the value and use up a linear payload?","values.drop.fields",\'\'\'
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
\'\'\'),
''')
before('(D,"derive-lists-a-type-once","accept"', '''(D,"derive-shared-and-mut","accept","Does a derived Drop ask once for a permission that one field's drop borrows with `&` and the other's with `&mut`?","values.drop.derive values.drop.call",J+EN+\'\'\'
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
\'\'\'),
''')
open(p,'w').write(s)

p='/tmp/gen49/rfc/0049.md'; s=open(p).read()
def sub(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
sub(" `values.drop.before-gives` only permits something, so it has no example of its own that is refused.","")
sub("    self.release()                        // the block: `&mut A`\n","    ..                                    // the block goes back to `A`, as in `deinit`\n")
sub("`Merged` differs from other types of an entry in one more way: there is no value of it, since it only says how two borrows are found. So a parameter may borrow a `Merged` too, but nothing holds one.",
"`Merged` differs from other types of an entry in one more way: there is no value of it, since it only says how two borrows are found. So it is an unsized type, as `str` is. A parameter may borrow a `Merged`, but nothing holds one, and it isn't given for an ordinary type parameter. The same goes for `T::NeedsMut` in generic code, which may be a `Merged`: it can be lent on, and not moved.")
sub("The other one: if one part borrows a permission with `&` and the other borrows it with `&mut`, they can't be combined, since `Needs` and `NeedsMut` are lent together. Such a type has to list the permission in `NeedsMut` only, so it has to know its parts.",
"The other one: if one part borrows a permission with `&` and the other borrows it with `&mut`, generic code can't combine them, since `Needs` and `NeedsMut` are lent together. A type that knows its parts lists the permission in `NeedsMut` only. The derive below does that too.")
sub("- **What it gives enters scope there.** If that is linear, it has to be used. So a guard's `drop` may give back what the function then gives to its caller.",
"- **What it gives enters scope there.** If that is linear, it has to be used. So a guard's `drop` may give back what the function then gives to its caller.\n- **What a function gives serves its drops first.** `fn end(a: Arena<k, Malloc>, v: Vec<u8, Arena<k, Malloc>>) gives(Arena<k, Malloc>) {}` drops `v` with the help of `a`, and then gives `a` to its caller.")
sub("- **A type with a `drop` that you write** is dropped as a whole, so it isn't taken apart, as today.",
"- **A type with a `drop` that you write** is dropped as a whole, so it isn't taken apart, as today. In generic code this holds where the `drop` applies. `Vec` has one for elements that can be dropped. A function for all `T: ?Discard`, such as `deinit`, can't use it, and so it may take the vector apart.")
sub("Fields are dropped one after the other, so the derive joins what they need with `Merged` and lists each permission type once.","Fields are dropped one after the other, so the derive joins what they need with `Merged` and lists each permission type once, with `&mut` if any field needs it so.")
sub("and no `drop` that a type declares is ever skipped.","and a `drop` that a type declares is never skipped without a word.")
sub("It is linear if what its `drop` needs depends on the hidden type.","It is linear if what its `drop` needs depends on the hidden type, or on a lifetime that it hides.")
sub("- **`Heap` isn't needed**, since nothing is allocated.","- **`Heap` isn't needed**, since nothing is allocated.\n- **An enum** may have a `drop` of its own too, and only that `drop` may match on the value to take a payload out.")if False else None
sub("| Ownership and permissions | `perm.tuple.parts` replaces `perm.tuple.mut`. `Merged` is only ever borrowed.","| Ownership and permissions | `perm.tuple.parts` replaces `perm.tuple.mut`. `Merged` is only ever borrowed, and unsized ([RFC 0052](0052-static-data.md)).")
open(p,'w').write(s)
open('/tmp/gen49/rfc/review.md','w').write("Reviews: two of the first versions, on 2026-12-10, and two of this text, on 2026-12-26. The issue lists the findings and the answers. The answers to the last review were checked by its author only for form, not by another reader.\n")

p='/home/user/rfc0049/issues/drop-needs-and-gives.md'; s=open(p).read().rstrip('\n')
s+='''

### 2026-12-26, fourth adversarial review

A second agent read the text with the answers above and reported ten findings and some smaller ones. It confirmed that the earlier ones are closed. It found no way to a false fact through `Merged`.

| # | Finding | Answer |
|---|---|---|
| 1 | A function that takes a permission and gives it back was refused: its parameters were dropped before what it gives was found. `std::mem::drop` was one of them | What a function gives is found first and kept. The drops may still borrow it (`values.drop.before-gives`) |
| 2 | "No value is let go without its `drop`" contradicts `deinit`, which takes a vector apart for every `T: ?Discard` | Whether a type has a `drop` of its own is asked at the types as they are where the code is checked |
| 3 | `T::NeedsMut` may be a `Merged`, of which there is no value. Generic code could move one, or give it for a type parameter | `Merged` is an unsized type. The two types of a trait may be unsized, so generic code only lends them |
| 4 | A type whose fields borrow one permission with `&` and with `&mut` got a derive that no caller could satisfy | The derive lists it with `&mut` only. A supplied `drop` is checked as one call |
| 5 | An instance that a derived `drop` passes by was linear as if declared so, and could not be taken apart | It is linear because of a field, and moving that out ends it |
| 6 | The end of a period took its permission without a word on the locals | It comes after them, as an `exit` does |
| 7 | A trait value that hides a lifetime could be dropped where the lifetime is not known | It is linear |
| 8 | `gen.any.layout` says that a type depends only on what it holds inline. Its drop does not | Revision row added |
| 9 | An enum with a `drop` of its own had no way to use up a linear payload | Its `drop` may match on `self` |
| 10 | `Held` and `Remains` still asked whether a type is linear | Revision row added |

One more point is settled without having asked the owner: `Needs` and `NeedsMut` may be unsized (3).
'''
open(p,'w').write(s)
