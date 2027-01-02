from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
s=read("all").split("        let values:")[0]+'''        let post: Snap<[Slot<T>; N]> -> Snap<[T; N]> -> Prop =
            |s: Snap<[Slot<T>; N]>| |v: Snap<[T; N]>|
                (forall |i: Nat| i < N ==> s[i] === Slot::Init(v[i])) &&
                (forall |i: Nat| i < N ==> matches!(s[i], Slot::Init(_)));
        let law: @(forall |s: Snap<[Slot<T>; N]>| forall |v: Snap<[T; N]>| s === write(v) ==> post(s)(v)) =
            |s: Snap<[Slot<T>; N]>, v: Snap<[T; N]>, eq| {
                let _values = wrapped<T, N>(s, v, eq);
                let _full = wrapped_full<T, N>(s, v, eq);
                _
            };
        mapped_loan<[Slot<T>; N], [T; N]>(&mut self, start, write, post) # (_, first, one, _, _, law)
    }
}
'''
(p/'arraypost').write_text(read('withpost')+read('arrlaws')+s)
s=read("newwrite")
s=s.replace('    let front_at:', '''    let size: @(forall |y: Snap<[T]>| length(snapshots(write(y))) === length(snapshots(y))) =
        |y: Snap<[T]>| {
            let _eq = points(y);
            _
        };
    let front_at:''').replace('    view_mut_from<[Slot<T>], [T]>(&mut s, start, write)','''    let back_law: @(forall |y: Snap<[T]>| reinterprets<[T], [Slot<T>]>(y, write(y))) =
        |y: Snap<[T]>| {
            let _n = size(y);
            let _all = back_at(y);
            _
        };
    let front_law: @(forall |y: Snap<[T]>| reinterprets<[Slot<T>], [T]>(write(y), y)) =
        |y: Snap<[T]>| {
            let _n = size(y);
            let _all = front_at(y);
            _
        };
    view_mut_from<[Slot<T>], [T]>(&mut s, start, write) # (_, _, one, back_law, front_law)''')
(p/"sizewrite").write_text(s)
s=read("newread")
s=s.replace("g.substitute().check();\n        let eq", "g.open(names!(slice_values)).substitute().check();\n        let eq")
(p/"openedread").write_text(s)
