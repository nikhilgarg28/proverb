p='/tmp/gen49/t49.py'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("fn close_fd(fd: i32) needs(&Globals, &Abort) { .. }","fn close_fd(fd: i32) needs(&Globals, &Abort) {}")
r("fn open() -> File needs(&Globals) { .. }","fn open() -> File needs(&Globals) { File { fd: 3 } }")
r("fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { .. }","fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let seal = Seal { _seal: () }; }")
r("SEAL.replace('gives(Gives) { .. }','{ .. }')","SEAL.replace(' gives(Gives) { let',' { let')")
r("fn journal() -> Journal { .. }","fn journal() -> Journal { Journal { _seal: () } }",2)
r("gives(@(final!(t).count === 0)) { .. }","gives(@(final!(t).count === 0)) { t = Tally { count: 0 }; }")
r("fn bump() needs(t: &mut Tally) { .. }","fn bump() needs(t: &mut Tally) { t = Tally { count: t.count + 1 }; }")
r("impl Fungible for Tally { fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)); }","impl Fungible for Tally { fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ } }")
r("{ e.* = other; }","{ e = other; }")
i=s.index("use std::lifetime::{Alive, Lifetime, Ref};"); j=s.index("''',\"k\"),",i)
s=s[:i]+"""use std::lifetime::{Alive, Lifetime, Ref};

pub struct Cursor<k: Lifetime> { at: Ref<k, u32> }
impl<k: Lifetime> Drop for Cursor<k> {
    type Needs = Alive<k>;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
pub fn alive<k: Lifetime>(c: Cursor<k>) needs(&Alive<k>) {}
pub fn late<k: Lifetime>(c: Cursor<k>) {}
"""+"''',\"is dropped here and its `drop` needs `&Alive<k>`\"),"+s[j+len("''',\"k\"),"):]
# imports: every std name that is not in the prelude
r("    for topic,name,verdict,q,rules,src,*err in C:\n","    for topic,name,verdict,q,rules,src,*err in C:\n        src=imports(src)\n")
r("def emit():\n","""def imports(src):
    want=[n for n in ('Allocator','Arena','ArenaKey','Malloc') if re.search(r'\\b'+n+r'\\b',re.sub(r'(?m)^use .*$','',src))]
    src=re.sub(r'(?m)^use std::alloc::.*\\n','',src).strip('\\n')
    if want:
        use='use std::alloc::'+(want[0] if len(want)==1 else '{'+', '.join(want)+'}')+';\\n'
        src=use+('' if src.startswith('use ') else '\\n')+src
    return src
def emit():
""")
r("import json,os,sys","import json,os,re,sys")
open(p,'w').write(s)
