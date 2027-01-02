import re
def rd(p): return open(p).read()
def wr(p,s): open(p,'w').write(s)
p='std/cell.prvb'; s=rd(p)
a="// What every new cell starts from.\n"
assert s.count(a)==1
s=s.replace(a,'''// The content of the cell `i`, for the types of std that keep a cell together
// with its right. They say which cell it is by its type: a proof about the cell
// would keep them out of a type that links to itself.
pub(crate) struct Content<i: CellId, T: ?Discard + ?Send> {
    ..,
}

pub(crate) fn put<T: ?Discard + ?Send, i: CellId>(v: T) -> Content<i, T>;

pub(crate) fn take<T: ?Discard + ?Send, i: CellId>(held: Content<i, T>) -> T;

// Where the content is.
pub(crate) fn spot<T: ?Discard + ?Send, i: CellId>(held: &Content<i, T>) -> Ptr<T>;

// The content under a claim that nobody else has: nothing is known of it.
pub(crate) fn hold_atomic<T: ?Discard + ?Send, i: CellId, j: CellId>(
    held: &Content<i, T>,
    right: &mut AtomicRight<j, Free>,
) -> (place: &mut T)
    needs(@(i === j));

'''+a)
s=s.replace('trusted "A new cell has an id','pub(crate) trusted "A new cell has an id')
for f in ['load','store','swap','exchange','add','sub','and','or','xor','min','max']:
    i=s.index(f"\nfn step_{f}<"); j=s.rfind("\ntrusted ",0,i); s=s[:j]+"\npub(crate) trusted "+s[j+9:]
wr(p,s)
p='std/sync/atomic_impl.prvb'; s=rd(p)
a=s.index("use std::cell"); b=s.index("impl Atomic<u32>")
R="step_"
s=s[:a]+'''use std::cell::{
    AtomicRight,
    CellId,
    Content,
    Free,
    born,
    hold_atomic,
    put,
    spot,
    step_add,
    step_and,
    step_exchange,
    step_load,
    step_max,
    step_min,
    step_or,
    step_store,
    step_sub,
    step_swap,
    step_xor,
    take,
};
use std::task::{sleep_at, wake_every, wake_first};

struct Atomic<T: Atom + Copy> {
    i: CellId,
    held: Content<i, T>,
    right: AtomicRight<i, Free>,
}

'''+s[s.index("impl<T: Atom + Copy> Atomic<T> {"):]
s=s.replace('''        let (i, cell, right) = PrimitiveCell::new(v);
        Atomic { cell, i, is: _, right: right.into_atomic() }''','''        let (i, right, _is) =
            born<
                T,
                {
                    snap!(v)
                },
            >();
        Atomic { i: i, held: put<T, i>(v), right: right.into_atomic() }''')
s=s.replace('''        let Atomic { cell, i: _i, is: _, right: _right } = self;
        cell.into_inner()''','''        let Atomic { i: _i, held, right: _right } = self;
        take(held)''')
s=s.replace("&mut self.cell.get_atomic_mut(&mut self.right) # (self.is);","&mut hold_atomic(&self.held, &mut self.right);")
def st(m): 
    n,args=m.group(1),m.group(2); n={'compare_exchange':'exchange'}.get(n,n).replace('fetch_','')
    return f"step_{n}(spot(&self.held), {args}, &self.right)"
s=re.sub(r"self\.cell\.(\w+)\(&self\.right, ([^()]*)\) # \([^)]*\)",st,s)
s=s.replace("        step_exchange(spot(&self.held), expected, v, order, failed, &self.right)\n",'''        let (done, old) =
            step_exchange(spot(&self.held), expected, v, order, failed, &self.right);
        if done {
            Result::Ok(expected)
        } else {
            Result::Err(old)
        }
''')
s=s.replace("self.cell.address()","spot(&self.held)")
wr(p,s)
