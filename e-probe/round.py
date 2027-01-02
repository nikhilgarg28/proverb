from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
a=read("array").replace("        let hi:", "        let _length = foundation::logical::length_is_len(xs);\n        let hi:")
(p/'array2').write_text(a)
s=read("byhand").replace('use std::partial::Slot;', '''use std::partial::Slot;
use foundation::logical::subst;
logic fn at(x: Snap<[Slot<u32>; 3]>, i: Nat, j: Nat, h: @(i < 3), b: @(j < 3), eq: @(j === i),
    known: @(matches!(x[j], Slot::Init(_)))) -> @(matches!(x[i], Slot::Init(_))) {
    let source: @(forall |q: @(j < 3)| matches!(x[j], Slot::Init(_))) = |_q| known;
    let target: @(forall |q: @(i < 3)| matches!(x[i], Slot::Init(_))) =
        subst(eq, |k: Nat| forall |q: @(k < 3)| matches!(x[k], Slot::Init(_)), source);
    target(h)
}''').replace('if decide!(i === 0) { _ } else if decide!(i === 1) { _ } else { _ };','''if decide!(i === 0) { at(x, i, 0, h, _, _, zero) }
        else if decide!(i === 1) { at(x, i, 1, h, _, _, one) }
        else { at(x, i, 2, h, _, _, two) };''')
(p/'hand').write_text(s)
s=read("loop").replace('fn repeat<','pub fn internal_repeat<').replace('    let v: Snap<Slot<T::Partial>> = Slot::Init(T::nothing());','''    let wrap: Snap<T::Partial> -> Snap<Slot<T::Partial>> = |x: Snap<T::Partial>| Slot::Init(x);
    let v = wrap(T::nothing());''').replace('let here: Snap<Slot<T::Partial>> = Slot::Init(snap!(item));','let here = wrap(snap!(item));')
(p/'loop2').write_text(s)
s=s.split("    let image:")[0]+"    out\n}\n"
(p/'loop3').write_text(s.replace('    gives(@(forall |j: Nat| j < N ==> snap!(out)[j] === T::nothing()))',''))
q=P('compiler/crates/driver/tests')
t=(q/'e_combined.rs').read_text().split('    let laws=')[0]+'''    check("array","",&read("array2"));
    check("manual","",&read("hand"));
    for name in ["loop2","loop3"] {
        let src=read(name);
        check(name,&src,&ready);
        check("use",&src,&read("repeat_src.prvb"));
        check("plain",&src.replace("T::Partial","Partial<T>"),&ready);
        let more=src.replace("let here = wrap(snap!(item));","let here = v;").replace("a[i].write(item);","a[i].write(item);");
        check("constant",&more,&ready);
    }
}
'''
(q/'e_repeat.rs').write_text(t)
