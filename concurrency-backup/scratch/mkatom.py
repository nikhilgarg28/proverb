import re
def rd(p): return open(p).read()
def wr(p,s): open(p,'w').write(s)
bits=['u8','u16','u32','u64','usize','i8','i16','i32','i64','isize','bool']
p='foundation/corp/seen.prvb'; s=rd(p); s=s.replace("{Atom, begins,","{Bits, begins,"); s=re.sub(r"\bAtom\b","Bits",s); wr(p,s)

traits='''// ---------------------------------------------------------------------
// What atomic steps read and write
// ---------------------------------------------------------------------

// Seals the traits below. The compiler has to know the types that they hold of.
mod known {
    pub trait Known {}
}

// The types with atomic steps: integers, `bool`, and what leads to something
// else, such as a `Ptr` or a `Ref`.
pub trait Atom: Known {
    // Whether a value is its bits and nothing else. What a pointer leads to
    // was written before, perhaps by another thread, so the steps that carry
    // one need an order that carries those writes too.
    open logic fn is_bits() -> bool;
}

// Whether a step with the order `O` may read a `T`, or write one.
pub open logic fn may_read<T: Atom, O: StepOrder>() -> bool {
    T::is_bits() || O::acquires()
}

pub open logic fn may_write<T: Atom, O: StepOrder>() -> bool {
    T::is_bits() || O::releases()
}

// The types with a `compare_exchange`. It compares bytes, and this is what
// different bytes say.
pub trait Compare: Atom {
    open logic fn differ(a: Snap<Self>, b: Snap<Self>) -> Prop;
}

'''
impls=''.join(f'''impl Known for {t} {{}}

impl Atom for {t} {{
    open logic fn is_bits() -> bool {{
        true
    }}
}}

impl Compare for {t} {{
    open logic fn differ(a: Snap<{t}>, b: Snap<{t}>) -> Prop {{
        <{t} as Bits>::word(a) !== <{t} as Bits>::word(b)
    }}
}}

''' for t in bits)
ptrs='''// A pointer to a block that is gone may have the address of one to a new
// block, so equal bytes say nothing of what it leads to.
impl<U: ?Discard + ?Send> Known for Ptr<U> {}

impl<U: ?Discard + ?Send> Atom for Ptr<U> {
    open logic fn is_bits() -> bool {
        false
    }
}

impl<U: ?Discard + ?Send> Compare for Ptr<U> {
    open logic fn differ(a: Snap<Ptr<U>>, b: Snap<Ptr<U>>) -> Prop {
        a !== b
    }
}

impl<k: Lifetime, U: ?Discard + ?Send> Known for Ref<k, U> {}

impl<k: Lifetime, U: ?Discard + ?Send> Atom for Ref<k, U> {
    open logic fn is_bits() -> bool {
        false
    }
}

'''
p='std/cell.prvb'; s=rd(p)
s=s.replace("use foundation::corp::atomic::{Atom, Counter,","use foundation::corp::atomic::{Bits, Counter,")
mark="// ---------------------------------------------------------------------\n// Rights that several may hold\n"
assert s.count(mark)==1
s=s.replace(mark,traits+impls+ptrs+mark)
def step(s,names,f):
    return s
R="@(may_read<T, O>() === true)"; W="@(may_write<T, O>() === true)"; F="@(may_read<T, F>() === true)"
def bits_only(s):
    # steps that learn the value from its bytes
    s=re.sub(r"fn step_take_if<T: Atom \+ Copy","fn step_take_if<T: Bits + Copy",s)
    s=s.replace("T: Atom + Counter + Copy","T: Atom + Bits + Counter + Copy") if False else s
    return s
s=bits_only(s)
# trusted steps
s=s.replace("    by: &AtomicRight<i, Free>,\n) -> T;\n\n#[attr(Lang { item: \"atomic.store\" })]",f"    by: &AtomicRight<i, Free>,\n) -> T\n    needs({R});\n\n#[attr(Lang {{ item: \"atomic.store\" }})]")
a=s.index("fn step_store<"); b=s.index(");\n",a); s=s[:b]+f")\n    needs({W});\n"+s[b+3:]
a=s.index("fn step_swap<"); b=s.index(") -> T;\n",a); s=s[:b]+f") -> T\n    needs({R}, {W});\n"+s[b+8:]
a=s.index("fn step_exchange<"); b=s.index("    gives(",a)
s=s[:a]+s[a:b].replace("T: Atom + Copy","T: Compare + Copy")+f"    needs({R}, {W}, {F})\n"+s[b:].replace("T::word(snap!(old)) !== T::word(snap!(expected))","T::differ(snap!(old), snap!(expected))",1)
wr(p,s)
def methods(p,cell):
    s=rd(p)
    ID="@(Self::id(snap!(self)) === i)"
    for name,extra in (('load',R),('store',W),('swap',R+", "+W)):
        a=s.index(f"fn {name}<O:")
        if cell:
            b=s.index(f"needs({ID})",a); s=s[:b]+f"needs({ID}, {extra})"+s[b+len(f"needs({ID})"):]
        else:
            m=re.compile(r"\)( -> T)?(;| \{)").search(s,a); 
            e=m.group(2); s=s[:m.start()]+")"+(m.group(1) or "")+f"\n        needs({extra})"+(";" if e==";" else "\n    {")+s[m.end():]
    # compare_exchange into an impl of its own
    a=s.index("fn compare_exchange<"); 
    st=s.rfind("\n\n",0,a)+2
    en=s.index("\n}\n",a)  # end of the impl block
    body=s[st:en]
    body=body.replace("T::word(x) !== T::word(snap!(expected))","T::differ(x, snap!(expected))")
    if cell: body=body.replace(f"needs({ID})",f"needs({ID}, {R}, {W}, {F})")
    else:
        i=body.index("        gives("); body=body[:i]+f"        needs({R}, {W}, {F})\n"+body[i:]
    ty="PrimitiveCell" if cell else "Atomic"
    s=s[:st].rstrip()+"\n}\n\nimpl<T: Compare + Copy> "+ty+"<T> {\n"+body+s[en:]
    if cell:
        # take_if
        a=s.index("fn take_if<"); st=s.rfind("\n\n",0,a)+2
        nx=s.index("fn put<",a); e=s.rfind("\n\n",0,nx)
        t=s[st:e]; s=s[:st]+s[e+2:]
        k=s.index("impl<T: Compare + Copy> PrimitiveCell<T> {")
        s=s[:k]+"impl<T: Bits + Copy> PrimitiveCell<T> {\n"+t+"\n}\n\n"+s[k:]
    wr(p,s)
methods('std/cell.prvb',True); methods('std/cell_impl.prvb',True)
methods('std/sync/atomic.prvb',False); methods('std/sync/atomic_impl.prvb',False)
p='std/sync/atomic.prvb'; s=rd(p); s=s.replace("use foundation::corp::atomic::{Atom, Counter, LoadOrder, StepOrder, StoreOrder};","use foundation::corp::atomic::{Counter, LoadOrder, StepOrder, StoreOrder};\nuse std::cell::{Atom, Compare, may_read, may_write};"); wr(p,s)
