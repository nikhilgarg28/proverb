from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
s=read("loop2e").replace('    let full: @(forall |j: Nat| j < N ==> matches!(x[j], Slot::Init(_))) =\n        |j, h| {\n            let _at = prefix(j, _, h);\n            _\n        };','''    let filled: @(matches!(v, Slot::Init(_))) = _;
    let full: @(forall |j: Nat| j < N ==> matches!(x[j], Slot::Init(_))) =
        |j, h| {
            let at: @(x[j] === v) = prefix(j, _, h);
            subst(sym(at), |s: Snap<Slot<T::Partial>>| matches!(s, Slot::Init(_)), filled)
        };''')
(p/'fill1').write_text(s)
s=s.replace('    let filled: @(matches!(v, Slot::Init(_))) = _;','''    let is_init: @(v === Slot::Init(T::nothing())) = _;
    let filled: @(matches!(v, Slot::Init(_))) = _;''')
(p/'fill2').write_text(s)
s=s.replace('    let is_init: @(v === Slot::Init(T::nothing())) = _;\n    let filled: @(matches!(v, Slot::Init(_))) = _;','''    let is_init: @(v === Slot::Init(T::nothing())) = _;''').replace('subst(sym(at), |s: Snap<Slot<T::Partial>>| matches!(s, Slot::Init(_)), filled)','''let init: @(x[j] === Slot::Init(T::nothing())) = trans(at, is_init);
            _''')
(p/'fill3').write_text(s)
s=read('public').replace('        std::logical::congr(eq, |xs: Snap<[Slot<u32>; 2]>| RowPartial { data: xs })','''        let build: Snap<[Slot<u32>; 2]> -> Snap<RowPartial> = |xs: Snap<[Slot<u32>; 2]>| RowPartial { data: xs };
        std::logical::congr(eq, build)''')
(p/'row1').write_text(s)
s=s.replace('let h = internal_array_returns<u32, 2>(v.data);\n        _','''let h = internal_array_returns<u32, 2>(v.data);
        let build: Snap<[u32; 2]> -> Snap<Row> = |xs: Snap<[u32; 2]>| Row { data: xs };
        std::logical::congr(h, build)''')
(p/'row2').write_text(s)
s=s.replace('let h = internal_array_opens<u32, 2>(v.data);\n        _','internal_array_opens<u32, 2>(v.data)').replace('internal_array_value<u32, 2>(p.data, _)','internal_array_value<u32, 2>(p.data, h)').replace('internal_array_closes<u32, 2>(p.data, _)','internal_array_closes<u32, 2>(p.data, h)')
(p/'row3').write_text(s)
q=P('compiler/crates/driver/tests')
t=(q/'e_cases.rs').read_text().split('    for n in')[0]+'''    for n in ["fill1","fill2","fill3"] {
        let s=read(n);
        check(n,&s,&read("repeat_src.prvb"));
        let short=s.split("    let out = a.finish();").next().unwrap().replace("    gives(@(forall |j: Nat| j < N ==> snap!(out)[j] === T::nothing()))","")+"    a.finish()\\n}\\n";
        check("short",&short,&read("repeat_src.prvb"));
    }
    let bridge=read("arrlaws")+&read("bridge");
    for n in ["row1","row2","row3"] { check(n,&bridge,&read(n)); }
}
'''
(q/'e_rows.rs').write_text(t)
