import sys
root=sys.argv[1]
p=root+'/std/cell.prvb'; s=open(p).read()
old=s[s.index("impl<T: Atom + Copy> PrimitiveCell<T> {\n    // The right again."):s.index("    pub fn load<O: LoadOrder")]
s=s.replace(old,"""impl<i: CellId> AtomicRight<i, Free> {
    // The right again, with what lay at the cell. Whoever has the claim itself
    // is the only one who uses the cell, but learns nothing about what others
    // left in it.
    pub fn into_right<T: Atom + Copy>(self, c: &PrimitiveCell<T>) -> (Right<i, T>, ())
        needs(@(PrimitiveCell::id(snap!(c)) === i));
}

impl<T: Atom + Copy> PrimitiveCell<T> {
""")
open(p,'w').write(s)
p=root+'/std/cell_impl.prvb'; s=open(p).read()
a=s.index("impl<T: Atom + Copy> PrimitiveCell<T> {\n    fn into_right"); b=s.index("    fn load<O: LoadOrder")
s=s[:a]+"""impl<i: CellId> AtomicRight<i, Free> {
    fn into_right<T: Atom + Copy>(self, _c: &PrimitiveCell<T>) -> (Right<i, T>, ())
        needs(@(PrimitiveCell::id(snap!(_c)) === i))
    {
        (unshared<T, i>(self), ())
    }
}

impl<T: Atom + Copy> PrimitiveCell<T> {
"""+s[b:]
open(p,'w').write(s)
