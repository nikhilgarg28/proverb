P={}
def d(cls,rep,ty,extra=''):
    return f"use foundation::mem::{{{cls}}};\nuse std::cell::{{Cell, PrimitiveCell}};\nuse std::sync::Atomic;\n#[repr({rep})]\n#[derive({cls})]\nstruct S {{ {extra}c: {ty} }}\nfn main() {{}}\n"
for cls in ('IntoBytes','FromBytes','TryFromBytes'):
    for rep in ('C','transparent'):
        P[f'd-ok-{cls}-{rep}']=d(cls,rep,'u32')
        for n,ty in (('prim','PrimitiveCell<u32>'),('cell','Cell<u32>'),('atomic','Atomic<u32>'),('arr','[PrimitiveCell<u32>; 2]')):
            P[f'd-no-{cls}-{rep}-{n}']=d(cls,rep,ty)
    P[f'b-ok-{cls}']=f"use foundation::mem::{cls};\nfn has<T: {cls} + ?Discard + ?Send>() {{}}\nfn main() {{ has<u32>() }}\n"
    for n,ty in (('prim','PrimitiveCell<u32>'),('cell','Cell<u32>'),('atomic','Atomic<u32>'),('arr','[Atomic<u32>; 2]')):
        P[f'b-no-{cls}-{n}']=f"use foundation::mem::{cls};\nuse std::cell::{{Cell, PrimitiveCell}};\nuse std::sync::Atomic;\nfn has<T: {cls} + ?Discard + ?Send>() {{}}\nfn main() {{ has<{ty}>() }}\n"
    g=f"use foundation::mem::{cls};\nuse std::cell::PrimitiveCell;\n#[repr(transparent)]\n#[derive({cls})]\nstruct W<T> {{ v: T }}\nfn has<T: {cls} + ?Discard + ?Send>() {{}}\nfn main() {{ has<W<%s>>() }}\n"
    P[f'g-ok-{cls}']=g%'u32'; P[f'g-no-{cls}']=g%'PrimitiveCell<u32>'
H="use foundation::mem::Coerce;\nuse std::cell::{Cell, PrimitiveCell};\nuse std::sync::Atomic;\n#[repr(transparent)]\nstruct W<T: ?Discard + ?Send> { v: T }\n#[repr(transparent)]\nstruct M { v: u32 }\n"
def c(f): return H+f+"\nfn main() {}\n"
for m,a,mm in (('ref','&','coerce_ref'),('mut','&mut ','coerce_mut'),('val','','coerce')):
    def fn(A,B): return c(f"fn go(x: {a}{A}) -> {a}{B} {{ x.{mm}() }}")
    for n,A,B in (('wrap','W<u32>','u32'),('new','u32','M')): P[f'c-ok-{m}-{n}']=fn(A,B)
    P[f'c-keep-{m}']=fn('W<PrimitiveCell<u32>>','PrimitiveCell<u32>')
    for n,A,B in (('open','PrimitiveCell<u32>','u32'),('make','u32','PrimitiveCell<u32>'),('through','W<PrimitiveCell<u32>>','u32'),('back','u32','W<PrimitiveCell<u32>>'),('inner','PrimitiveCell<M>','PrimitiveCell<u32>'),('inner2','PrimitiveCell<u32>','PrimitiveCell<M>'),('cell','W<Cell<u32>>','u32'),('cell2','Cell<u32>','PrimitiveCell<u32>'),('atomic','W<Atomic<u32>>','u32'),('atomic2','Atomic<u32>','PrimitiveCell<u32>'),('arr','[PrimitiveCell<u32>; 2]','[u32; 2]')):
        P[f'c-no-{m}-{n}']=fn(A,B)
def u(a,b,r='u32',more=''):
    return f"use std::cell::{{Cell, PrimitiveCell}};\nuse std::sync::Atomic;\n#[repr(C)]\nstruct P {{ c: {a}, z: u32 }}\n#[repr(C)]\n#[derive(!Discard)]\nunion U {{ A({a}), B({b}) }}\nfn go(x: &U) -> {r} {{ x.common(0) }}\nfn main() {{}}\n"
P['u-ok']=u('u32','u32').replace('#[derive(!Discard)]\n',''); P['u-ok2']=u('u32','P').replace('#[derive(!Discard)]\n','')
for n,a in (('prim','PrimitiveCell<u32>'),('cell','Cell<u32>'),('atomic','Atomic<u32>')):
    for dd in ('','#[derive(!Discard)]\n'):
        k='l' if dd else 'p'
        P[f'u-no-{n}-one-{k}']=u(a,'u32').replace('#[derive(!Discard)]\n',dd)
        P[f'u-no-{n}-both-{k}']=u(a,a).replace('#[derive(!Discard)]\n',dd)
        P[f'u-no-{n}-struct-{k}']=u(a,'P').replace('#[derive(!Discard)]\n',dd)
        P[f'u-no-{n}-self-{k}']=u(a,a,a).replace('#[derive(!Discard)]\n',dd)
for k,v in P.items(): open(k+'.prvb','w').write(v)
