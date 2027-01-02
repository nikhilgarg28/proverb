from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
a=read('arrmut').split('        let r = &mut')[0]
end='''        view_mut_from<[Slot<T>; N], [T; N]>(&mut self, start, write) # (_, first, one, _, _)
    }
}
'''
all='''        let values: @(forall |s: Snap<[Slot<T>; N]>| forall |v: Snap<[T; N]>| s === write(v) ==>
            (forall |i: Nat| i < N ==> s[i] === Slot::Init(v[i]))) =
            |s: Snap<[Slot<T>; N]>, v: Snap<[T; N]>, eq| wrapped<T, N>(s, v, eq);
        let full_after: @(forall |s: Snap<[Slot<T>; N]>| forall |v: Snap<[T; N]>| s === write(v) ==>
            (forall |i: Nat| i < N ==> matches!(s[i], Slot::Init(_)))) =
            |s: Snap<[Slot<T>; N]>, v: Snap<[T; N]>, eq| wrapped_full<T, N>(s, v, eq);
'''
(p/'all').write_text(a+all+end)
(p/'simple').write_text(a+'''        let full_after: @(forall |v: Snap<[T; N]>| forall |i: Nat| i < N ==> matches!(write(v)[i], Slot::Init(_))) =
            |v: Snap<[T; N]>| wrapped_full<T, N>(write(v), v, _);
'''+end)
(p/'eq').write_text(a.split('        gives(')[0]+'''        gives(
            @(snap!(self) === internal_opened<T, N>(snap!(r))),
            @(snap!(final!(self)) === internal_opened<T, N>(snap!(final!(r)))),
            @(forall |v: Snap<[T; N]>| forall |i: Nat| i < N ==> internal_opened<T, N>(v)[i] === Slot::Init(v[i])),
            @(forall |v: Snap<[T; N]>| forall |i: Nat| i < N ==> matches!(internal_opened<T, N>(v)[i], Slot::Init(_))),
        )
'''+(p/'simple').read_text().split('        )\n',1)[1])
s=read('stdslice').replace('let eq: @(y === map_slice','let chosen: @(slice_values<T>(x, full) === map_slice').replace('        let mapped =','        let eq = trans(selected, chosen);\n        let mapped =')
s=s.replace('        let point:','''        let every: @(forall |i: Nat| i < length(snapshots(x)) ==> i < length(snapshots(y)) ==> y[i] === f(x[i])) = _;
        let point:''').replace('let at: @(y[i] === f(x[i])) = _;', 'let at: @(y[i] === f(x[i])) = every(i, a, _b);')
(p/'newread').write_text(s)
s=read('stdwrite').replace('            let hit: @(write(y)[i] === Slot::Init(y[i])) = _;','''            let each: @(forall |j: Nat| j < length(snapshots(y)) ==> j < length(snapshots(write(y))) ==> write(y)[j] === Slot::Init(y[j])) = _;
            let hit: @(write(y)[i] === Slot::Init(y[i])) = each(i, _, _);''')
(p/'newwrite').write_text(s)
s=read("newread")
s=s.replace('open logic fn slice_values<','''open logic fn empty_slice<T: ?Discard + ?Send>() -> Snap<[T]> {
    let xs: List<Snap<T>> = List::Nil;
    let zero: @(length(xs) === 0) = _;
    slice_of<T>(xs, _)
}

open logic fn slice_values<''').replace('''        let xs: List<Snap<T>> = List::Nil;
        let zero: @(length(xs) === 0) = _;
        slice_of<T>(xs, _)''','''        empty_slice<T>()''').replace('        let branch: @(decide!(length(snapshots(x)) === 0) === false)', '        let nz: @(!(length(snapshots(x)) === 0)) = _;\n        let branch: @(decide!(length(snapshots(x)) === 0) === false)')
(p/'otherread').write_text(s)
s=read("mut_slice").split("        let r =")[0]+'''        let after: @(forall |s: Snap<[Slot<T>]>| forall |v: Snap<[T]>| s === wrap<T>(v) ==>
            length(snapshots(s)) === length(snapshots(v)) &&
            (forall |i: Nat| i < length(snapshots(s)) ==> i < length(snapshots(v)) ==> s[i] === Slot::Init(v[i])) &&
            (forall |i: Nat| i < length(snapshots(s)) ==> matches!(s[i], Slot::Init(_)))) =
            |s: Snap<[Slot<T>]>, v: Snap<[T]>, eq| slice_written<T>(s, v, eq);
        lend<T>(&mut self, start)
    }
}
'''
(p/'mut2').write_text(s)
