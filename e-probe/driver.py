from pathlib import Path as P
p=P('compiler/crates/driver/tests')
t=(p/'e_private.rs').read_text().split('    let laws=')[0]
(p/'e_cases.rs').write_text(t+'''    for n in ["manual","array2a","array2b"] { check(n,"",&read(n)); }
    for n in ["loop2a","loop2b"] { check(n,&read(n),&read("repeat_src.prvb")); }
    let laws=read("arrlaws");
    check("loan",&(laws.clone()+&read("eq")),&read("testloan"));
    let bridge=laws+&read("bridge");
    check("manualderive",&bridge,&read("manualderive"));
    check("congr",&bridge,&read("manualderive").replace("let h = internal_array_returns<u32, 2>(v.data);\\n        _","let h = internal_array_returns<u32, 2>(v.data);\\n        std::logical::congr(h, |xs: Snap<[u32; 2]>| Row { data: xs })"));
}
'''.replace('&read("testloan")','&read("testloan").replace("use std::partial::Slot;", "").split("fn main").last().map(|s|format!("fn main{s}")).unwrap()'))
(p/'e_slices.rs').write_text(t+'''    for n in ["nread","directread","paired"] { check(n,&read(n),&ready); }
    check("size",&read("newwrite").replace("    view_mut_from<","    let size: @(forall |y: Snap<[T]>| length(snapshots(write(y))) === length(snapshots(y))) = |y: Snap<[T]>| { let _p = points(y); _ };\\n    view_mut_from<"),&ready);
}
''')
s=(p/'e_slices.rs').read_text()
s=s.replace('    check("size",','''    let orig=read("stdslice");
    for name in ["_","prove!(_) by |g: Goal| g.search(names!())","prove!(_) by |g: Goal| g.substitute().check()"] {
        let change=orig.replace("let eq: @(y === map_slice<Slot<T>, T>(x, f, bound)) = prove!(_) by |g: Goal| g.substitute().check();",&format!("let eq: @(y === map_slice<Slot<T>, T>(x, |s: Snap<Slot<T>>| payload<T>(s, seed), bound)) = {name};"));
        check(name,&change,&ready);
    }
    let with_length=read("nread").replace("let chosen: @(slice_values<T>(n, x, full, size) ===", "let eq: @(y ===").replace("let eq: @(y === map_slice<Slot<T>, T>(x, f, bound)) = trans(selected, chosen);","");
    check("with_length",&with_length,&ready);
    check("size",''')
(p/'e_slices.rs').write_text(s)
