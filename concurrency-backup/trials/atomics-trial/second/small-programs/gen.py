H="""use std::logical::{Nat, Snap};
use std::marker::{Copy, Logical};
pub trait Counter { logic fn number(v: Snap<Self>) -> Nat; logic fn modulus() -> Nat; }
logic fn found<S: Logical + Copy>(f: Nat -> S -> S, v: Nat, d: S) -> S { f(v)(d) }
logic fn holds(f: Nat -> Nat) -> Prop { forall |v: Nat| f(v) === f(v) }
"""
c={
'f':"fn one<S: Logical + Copy, late: (Nat -> S -> S)>(d0: S) -> (d: S, old: u32, lt: @(d === found<S>(late, 0, d0))) { loop {} }",
'g':"fn one<T: Counter + Copy>(n: T) needs(ok: @(holds(|v: Nat| (v + T::number(snap!(n))) % T::modulus()))) { }",
'h':"fn one<T: Counter + Copy>(n: T) needs(ok: @(holds(|v: Nat| v + 1))) { }",
'i':"logic fn add(n: Nat, m: Nat) -> Nat -> Nat { |v: Nat| (v + n) % m }\nfn one<T: Counter + Copy>(n: T) needs(ok: @(holds(add(T::number(snap!(n)), T::modulus())))) { }",
}
for k,v in c.items(): open(k+'.prvb','w').write(H+v+"\nfn main() {}\n")
c={
'j':"fn one<S: Logical + Copy>(late: Nat -> S -> S, d0: S) -> (d: S, old: u32, lt: @(d === found<S>(late, 0, d0))) { loop {} }",
'k':"fn one<S: Logical + Copy>(late: Nat -> S -> S, d0: S) -> (d: S, old: u32, lt: @(d === late(0)(d0))) needs(ok: @(forall |v: Nat| late(v)(d0) === d0)) { loop {} }",
'l':"fn one<S: Logical + Copy, late: (Nat -> Nat)>(d0: S) needs(ok: @(holds(late))) { }",
'm':"fn one<n: Nat>(d0: u32) needs(ok: @(found<Nat>(|v: Nat| |w: Nat| v + n, n, 1) === 0)) { }",
}
for k,v in c.items(): open(k+'.prvb','w').write(H+v+"\nfn main() {}\n")
