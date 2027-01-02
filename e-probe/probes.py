from pathlib import Path
def save(k,s): Path('e-probe/'+k+'.prvb').write_text(s)
r=Path('target/e/rest').read_text()
head=Path('std/slot_arrays.prvb').read_text().split('impl<')[0]+'''use foundation::logical::{trans, congr};
use foundation::mem::{same_array, view_mut_from, view_as};
'''
a=r[:r.index('impl<')]
body=r[r.index('impl<'):r.index('use foundation::logical')]
body=body[body.index('pub fn'):body.index('    }\n}')+5].replace('pub fn finish_mut(&mut self)','fn lend<T: ?Discard + ?Send, const N: usize>(s: &mut [Slot<T>; N])').replace('self','s')
save('loan',head+a+body)
save('injective',head+a)
save('typ',head+a+body.replace('|y, i,','|y: Snap<[T; N]>, i: Nat,').replace('|y, z,','|y: Snap<[T; N]>, z: Snap<[T; N]>,').replace('|v, i,','|v: Snap<[T; N]>, i: Nat,').replace('|i, h|','|i: Nat, h|'))
sl=r[r.index('use foundation::logical'):].replace('logic fn slice_values<','open logic fn slice_values<').replace('g.search(names!(slice_values))','g.substitute().check()').replace('let empty =','let branch: @(decide!(length(snapshots(x)) === 0) === true) = _;\n        let empty =').replace('let bound:', 'let branch: @(decide!(length(snapshots(x)) === 0) === false) = _;\n        let bound:').replace('trans(hit, congr(sym(at), |v: Snap<T>| Slot::Init(v)))','subst(sym(at), |v: Snap<T>| x[i] === Slot::Init(v), hit)')
sl=sl.replace('impl<T: ?Discard + ?Send> [Slot<T>] {\n    pub fn finish_ref(&self)','fn lend<T: ?Discard + ?Send>(s: &[Slot<T>])').replace('self','s').rstrip()[:-1]
save('slice',head+sl)
save('onlyslice',head+sl.split('logic fn slice_values_at')[0])
save('noLoan',head+'''fn probe<T: ?Discard + ?Send, const N: usize>(s: &[Slot<T>; N]) -> (r: &[T; N])
        needs(full: @(forall |i: Nat| i < N ==> matches!(snap!(s)[i], Slot::Init(_))))
        gives(@(forall |i: Nat| i < N ==> snap!(s)[i] === Slot::Init(snap!(r)[i])))
    {
        let x = snap!(s);
        let y = values<T, N>(x, full);
        let _images = slot_image<T>();
        let filled: @(forall |v: Snap<T>| reinterprets<Slot<T>, T>(Slot::Init(v), v)) = _;
        let each: @(forall |i: Nat| i < N ==> i < N ==> reinterprets<Slot<T>, T>(x[i], y[i])) =
            |i, a, _b| filled_image<T>(x[i], y[i], values_at<T, N>(x, full, i, a), filled);
        let point: @(forall |i: Nat| i < N ==> x[i] === Slot::Init(y[i])) =
            |i, h| values_at<T, N>(x, full, i, h);
        view_as<[Slot<T>; N], [T; N]>(&s, y)
    }
''')
