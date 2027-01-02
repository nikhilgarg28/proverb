cd /tmp/w10/lv2; M='fn main() -> u32 { 42 }'
H='use std::logical::ModelOf;
pub enum E { A(u32), B(bool), C }'
N='use std::logical::ModelOf;
use std::boxed::Box;
use std::alloc::Malloc;
#[derive(!Discard)] pub struct Node { pub value: u32, pub next: Option<Box<Node, Malloc>> }
#[derive(!Discard)] pub enum E { A(u32), B(bool), C, D(Node) }'
w(){ printf '%s\n' "$2" "$3" "$M" > $1.prvb; }
w i1 "$H" 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(k) => k > 2, E::B(n) => n === true, E::C => true } }'
w i2 "$N" 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(k) => k > 2, E::B(n) => n === true, _ => false } }'
w i3 "$N" 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::B(n) => n === true, _ => false } }'
w i4 "$N" 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(k) => k > 2, _ => false } }'
w i5 "$N" 'pub open logic fn c(v: ModelOf<E>) -> Prop { match v { E::A(k) => k > 2, _ => true } }'
