// A program's method calls generic Rust functions with the type `S` that Rust picked. Each such call is an entry of the
// table, made for the real `S`. So Rust never sees the stand-in as a type.
use std::{any::type_name, fmt::Debug};
// a crate
pub trait Ser: Sized { type Ok: Debug; type Err: Debug; fn num(self, n: u32) -> Result<Self::Ok, Self::Err>; fn some<T: Save + ?Sized>(self, t: &T) -> Result<Self::Ok, Self::Err>; fn err(m: &str) -> Self::Err; }
pub trait Save { fn save<S: Ser>(&self, s: S) -> Result<S::Ok, S::Err>; }
pub struct Text(pub String); pub struct Len;
impl Ser for Text { type Ok = String; type Err = String; fn num(self, n: u32) -> Result<String, String> { Ok(self.0 + &n.to_string()) } fn some<T: Save + ?Sized>(self, t: &T) -> Result<String, String> { t.save(Text(self.0 + "Some:")) } fn err(m: &str) -> String { m.into() } }
impl Ser for Len { type Ok = usize; type Err = u8; fn num(self, n: u32) -> Result<usize, u8> { Ok(n.to_string().len()) } fn some<T: Save + ?Sized>(self, t: &T) -> Result<usize, u8> { Ok(1 + t.save(Len)?) } fn err(m: &str) -> u8 { m.len() as u8 } }
pub struct Inner(pub u32); // its `save` makes an error without a value of `S`
impl Save for Inner { fn save<S: Ser>(&self, s: S) -> Result<S::Ok, S::Err> { if self.0 == 0 { Err(S::err("zero")) } else { s.num(self.0) } } }
pub fn twice<S: Ser>(s: S, n: u32) -> Result<S::Ok, S::Err> { if n > 9 { return Err(S::err(type_name::<S>())) } s.num(n * 2) }
// the bridge
type P = *mut (); type Res = Result<P, P>; fn bx<T>(t: T) -> P { Box::into_raw(Box::new(t)).cast() } unsafe fn un<T>(p: P) -> T { unsafe { *Box::from_raw(p.cast::<T>()) } }
#[derive(Clone, Copy)] struct Table { num: unsafe fn(P, u32) -> Res, some_leaf: unsafe fn(P, &Leaf) -> Res, inner_save: unsafe fn(&Inner, P) -> Res, twice: unsafe fn(P, u32) -> Res }
fn out<S: Ser>(r: Result<S::Ok, S::Err>) -> Res { r.map(bx).map_err(bx) }
struct Of<S>(S); impl<S: Ser> Of<S> { const T: &'static Table = &Table { num: |p, n| out::<S>(unsafe { un::<S>(p) }.num(n)), some_leaf: |p, t| out::<S>(unsafe { un::<S>(p) }.some(t)), inner_save: |i, p| out::<S>(i.save(unsafe { un::<S>(p) })), twice: |p, n| out::<S>(twice(unsafe { un::<S>(p) }, n)) }; }
macro_rules! via { ($t:ty, $f:path) => { impl Save for $t { fn save<S: Ser>(&self, s: S) -> Result<S::Ok, S::Err> { unsafe { match $f(self, Of::<S>::T, bx(s)) { Ok(p) => Ok(un(p)), Err(p) => Err(un(p)) } } } } } }
// the program: compiled once, knows only the table
pub struct Leaf(u32); pub enum Mine { Plain(u32), Nested(Leaf), Delegate(Inner), Helper(u32) }
fn leaf(l: &Leaf, t: &Table, s: P) -> Res { unsafe { (t.num)(s, l.0) } }
fn mine(m: &Mine, t: &Table, s: P) -> Res { unsafe { match m { Mine::Plain(n) => (t.num)(s, *n), Mine::Nested(l) => (t.some_leaf)(s, l), Mine::Delegate(i) => (t.inner_save)(i, s), Mine::Helper(n) => (t.twice)(s, *n) } } }
via!(Leaf, leaf); via!(Mine, mine);
fn main() { let all = [Mine::Plain(12), Mine::Nested(Leaf(345)), Mine::Delegate(Inner(6)), Mine::Delegate(Inner(0)), Mine::Helper(7), Mine::Helper(10)];
    let a: Vec<_> = all.iter().map(|m| m.save(Text(String::new()))).collect(); let b: Vec<_> = all.iter().map(|m| m.save(Len)).collect(); println!("{a:?}\n{b:?}");
    assert_eq!(a[..5], [Ok("12".into()), Ok("Some:345".into()), Ok("6".into()), Err("zero".into()), Ok("14".into())]); assert_eq!(b[..5], [Ok(2), Ok(4), Ok(1), Err(4), Ok(2)]);
    assert!(a[5].as_ref().unwrap_err().ends_with("Text")); } // the real type, not a stand-in
