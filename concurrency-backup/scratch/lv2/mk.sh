cd /tmp/w10/lv2; H='use std::logical::ModelOf;
use std::boxed::Box;
use std::vec::Vec;
use std::alloc::Malloc;
#[derive(!Discard)] pub struct Node { pub value: u32, pub next: Option<Box<Node, Malloc>> }
#[derive(!Discard)] pub enum E { A(u32, Node), B(bool), C }
#[derive(!Discard)] pub struct S { pub head: Node, pub count: u32, pub e: E, pub s: T }
#[derive(!Discard)] pub struct T { pub head: Node, pub count: u32 }'
M='fn main() -> u32 { 42 }'
w(){ printf '%s\n' "$H" "$2" "$M" > $1.prvb; }
w h1 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(k, _) => k > 2, E::B(n) => n === true, E::C => true } }'
w h2 'pub open logic fn c(v: ModelOf<S>) -> Prop { match v.e { E::A(k, _) => k > 2, E::B(n) => n === true, E::C => true } }'
w h3 'pub open logic fn c(v: ModelOf<S>) -> Prop { match v.s { T { count: k, .. } => k > 2 } }'
w h4 'pub open logic fn c(v: ModelOf<S>) -> Prop { matches!(v.e, E::A(k, _) if k > 2) }'
w h5 'pub open logic fn c(v: ModelOf<E>) -> Prop { matches!(v, E::A(k, _) if k > 2) }'
w h6 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(_, n) => n.value > 2, _ => false } }'
w h7 'pub open logic fn c(v: ModelOf<S>) -> Prop { match v.e { E::A(_, n) => n.value > 2, _ => false } }'
w h8 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(_, Node { value: k, .. }) => k > 2, _ => false } }'
w h9 'pub open logic fn c(v: ModelOf<S>) -> Prop { match v.e { E::A(k, _) => k > 2, E::B(n) => n === true, E::C => true } }
pub fn f(v: &S) -> (r: bool) gives(@(r === true <==> c(v))) { match &v.e { E::A(k, _) => k > 2, E::B(n) => n, E::C => true } }'
