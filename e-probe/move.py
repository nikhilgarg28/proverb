from pathlib import Path
s=Path('std/slot_arrays.prvb').read_text()
s=s[s.index('use foundation::mem'):].replace('reinterprets, reinterpret, map_array, map_array_at,\n    array_images, empty_array,','array_images, empty_array, map_array, map_array_at, reinterpret, view_as,')
s=s.replace('fn values<','fn slot_values<').replace('values<T, N>','slot_values<T, N>')
a=s.index('impl<')
b=s.index('        let _images',a)
c=s.index('        let r:',b)
d=s.index('\n}',c)
s=s[:a]+'''#[attr(Erase)]
fn array_image<T: ?Discard + ?Send, const N: usize>(
    x: Snap<[Slot<T>; N]>, y: Snap<[T; N]>,
    full: @(forall |i: Nat| i < N ==> matches!(x[i], Slot::Init(_))),
)
    needs(eq: @(y === slot_values<T, N>(x, full)))
    gives(
        @(forall |i: Nat| i < N ==> x[i] === Slot::Init(y[i])),
        @(forall |i: Nat| i < N ==> i < N ==> reinterprets<Slot<T>, T>(x[i], y[i])),
    )
{
    let point: @(forall |i: Nat| i < N ==> x[i] === Slot::Init(y[i])) =
        |i, h| subst(sym(eq), |z: Snap<[T; N]>| x[i] === Slot::Init(z[i]), values_at<T, N>(x, full, i, h));
    let _images = slot_image<T>();
    let filled: @(forall |v: Snap<T>| reinterprets<Slot<T>, T>(Slot::Init(v), v)) = _;
    let each: @(forall |i: Nat| i < N ==> i < N ==> reinterprets<Slot<T>, T>(x[i], y[i])) =
        |i, a, _b| filled_image<T>(x[i], y[i], point(i, a), filled);
}

'''+s[a:b]+'''        array_image<T, N>(x, y, full);
'''+s[c:d]+ '\n\n'+s[s.index('    pub fn finish'):b].replace('finish(self) -> (r: [','finish_ref(&self) -> (r: &[')+'''        array_image<T, N>(x, y, full);
        let r = &view_as<[Slot<T>; N], [T; N]>(&self, y);
'''+s[s.index('        let eq:',c):]
Path('e-probe/transfer').write_text(s)
