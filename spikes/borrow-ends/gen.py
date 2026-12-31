"""Write ampN.prvb and refN.prvb to DIR: 3N functions that borrow by `&`, and
the same with stored references. Usage: gen.py N DIR"""
import sys
N=int(sys.argv[1])
h='use std::lifetime::{Lifetime, Ref, RefMut, Alive};\npub struct P { pub a: u32, pub b: u32 }\n'
def amp(i): return f'''fn g{i}(p: &P, x: u32) -> u32 {{ if p.a > x {{ p.b }} else {{ p.a.wrapping_add({i}) }} }}
fn m{i}(p: &mut P, x: u32) {{ p.a = p.b.wrapping_add(x); p.b = x; }}
fn f{i}(x: u32) -> u32 {{ let mut p = P {{ a: x, b: {i} }}; let y = g{i}(&p, 3); m{i}(&mut p, y); g{i}(&p, y) }}
'''
def ref(i): return f'''fn g{i}<k: Lifetime>(p: Ref<k, P>, x: u32) -> u32 needs(&Alive<k>) {{ let q = &p.deref(); if q.a > x {{ q.b }} else {{ q.a.wrapping_add({i}) }} }}
fn m{i}<k: Lifetime>(mut p: RefMut<k, P>, x: u32) needs(&Alive<k>) {{ let q = &mut p.deref_mut(); q.a = q.b.wrapping_add(x); q.b = x; }}
fn f{i}(x: u32) -> u32 {{ let mut p = P {{ a: x, b: {i} }}; let y = using p.lend() as r {{ g{i}(r, 3) }}; using p.lend_mut() as r {{ m{i}(r, y); }} using p.lend() as r {{ g{i}(r, y) }} }}
'''
for n,fn in (('amp',amp),('ref',ref)):
    open(f'{sys.argv[2]}/{n}{N}.prvb','w').write((h if n=='ref' else h.split('\n',1)[1])+''.join(fn(i) for i in range(N))+f'fn main() -> u32 {{ let mut s = 0u32; '+''.join(f's = s.wrapping_add(f{i}({i})); ' for i in range(0,N,50))+' s }\n')
