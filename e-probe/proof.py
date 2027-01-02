from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
for name,t,v in [("array2","Slot<u32>","v"),("loop2","Slot<T::Partial>","here")]:
    a=read(name+"a")
    mod=f'modify(xs, model!(i), |_q: Snap<{t}>| {v})'
    s=a.replace('        let longer = ',f'''        let _length_after = foundation::logical::modified_length(xs, model!(i), |_q: Snap<{t}>| {v});
        let longer: @(forall |j: Nat| j < i + 1 ==> forall |b: @(j < length({mod}))| read_at({mod}, j, b) === v) = ''')
    (p/(name+"c")).write_text(s)
    (p/(name+"d")).write_text(s.replace('longer(j, h, _);','{ let hit = longer(j, h, _); _ };'))
    if v=="here":
        (p/(name+"e")).write_text(s.replace('a[i].write(item);','a[i] = Slot::Init(item);'))
a=read('arraypost').split('// The derive')[1].split('\n',1)[1].replace('mapped_loan<','foundation::mem::view_mut_proved<')
sig='''(forall |i: Nat| i < N ==> s[i] === Slot::Init(v[i])) &&
                (forall |i: Nat| i < N ==> matches!(s[i], Slot::Init(_)))'''
fn='''logic fn written_slots<T: ?Discard + ?Send, const N: usize>(
    s: Snap<[Slot<T>; N]>, v: Snap<[T; N]>,
    eq: @(s === internal_opened<T, N>(v)),
) -> @('''+sig+''') {
    let values = wrapped<T, N>(s, v, eq);
    let filled = wrapped_full<T, N>(s, v, eq);
    _
}

'''
a=a.replace('impl<T:',fn+'impl<T:')
a=a.split('eq| {\n                let _values')[0]+'''eq| written_slots<T, N>(s, v, eq);
        foundation::mem::view_mut_proved<[Slot<T>; N], [T; N]>(&mut self, start, write, post) # (_, first, one, _, _, law)
    }
}
'''
(p/'arrproved').write_text(a)
(p/'arrinline').write_text(a.replace('==> post(s)(v)', '==> ('+sig+')'))
s=read('manualderive').replace('struct Row','pub struct Row').replace('{ data: [','{ pub data: [',2)
(p/'public').write_text(s)
q=P('compiler/crates/driver/tests')
t=(q/'e_cases.rs').read_text().replace('["manual","array2a","array2b"]','["array2c","array2d"]').replace('["loop2a","loop2b"]','["loop2c","loop2d","loop2e"]').replace('read("manualderive")','read("public")')
t=t.replace('    check("loan",&(laws.clone()+&read("eq")),','    for name in ["arrproved","arrinline"] { check(name,&read(name),').replace('unwrap());\n    let bridge','unwrap()); }\n    let bridge')
(q/'e_next.rs').write_text(t)
