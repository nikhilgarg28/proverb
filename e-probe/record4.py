from pathlib import Path as P
p=P('e-probe')
read=lambda n:(p/n).read_text()
s=read('fill1').replace('    let out = a.finish();','''    let saved: @(forall |j: Nat| j < N ==> x[j] === Slot::Init(T::nothing())) =
        |j, h| prefix(j, _, h);
    let out = a.finish();''').replace('let _at = prefix(j, _, h);','let _at = saved(j, h);')
(p/'saved1').write_text(s)
a=read('row2')
c='        RowPartial { data: [Slot::Uninit; 2] }'
(p/'row4').write_text(a.replace(c,'''        let p = RowPartial { data: [Slot::Uninit; 2] };
        let eq: @(snap!(p) === Self::nothing()) = _;
        let init: @(forall |i: Nat| i < 2 ==> snap!(p).data[i] === Slot::Uninit) = _;
        p # (init, eq)''',1))
(p/'row5').write_text(a.replace(c,'''        let data: [Slot<u32>; 2] = [Slot::Uninit; 2];
        let init: @(forall |i: Nat| i < 2 ==> snap!(data)[i] === Slot::Uninit) = _;
        let p = RowPartial { data: data };
        p # (init, _)''',1))
(p/'row6').write_text(a.replace('@(forall |i: Nat| i < 2 ==> snap!(p).data[i] === Slot::Uninit), ',''))
(p/'row7').write_text(a.replace('@(forall |i: Nat| i < 2 ==> snap!(p).data[i] === Slot::Uninit), ','@(snap!(p).data === snap!([Slot<u32>::Uninit; 2])), '))
q=P('compiler/crates/driver/tests')
t=(q/'e_cases.rs').read_text().split('    for n in')[0].replace('let base=base+extra;', 'let base=base.replace("open logic fn internal_opened", "pub open logic fn internal_opened");')+'''    let bridge=read("bridge");
    for n in ["row4","row5","row6","row7","derived.prvb"] {check(n,&bridge,&read(n));}
    let src=read("saved1");
    check("save",&src,&read("repeat_src.prvb"));
    let test=read("repeat_src.prvb")+"\\nfn main() -> u32 { let _a = make<u32, 0>(); let _b = make<u32, 4>(); 42 }";
    let short=src.split("    let saved:").next().unwrap().replace("    gives(@(forall |j: Nat| j < N ==> snap!(out)[j] === T::nothing()))","")+"    a.finish()\\n}\\n";
    check("short",&short,&test);
    w.write("std/partial.prvb",base.clone()+&short);
    w.write("test.prvb",test);
    report("run",w.run(&["run","--std","std","test.prvb"]));
}
'''
(q/'e_record.rs').write_text(t)
