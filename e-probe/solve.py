from pathlib import Path as P
p=P('e-probe')
read=lambda n:(p/n).read_text()
def exact(s):
    s=s.replace('use foundation::logical::{length, read_at, snapshots, List};','use foundation::logical::snapshots;').replace('use foundation::logical::{length, snapshots};','use foundation::logical::snapshots;')
    for src,dst,x,y in [('Slot<T>','T','write(y)','y'),('T','Slot<T>','y','write(y)')]:
        a=f'forall |i: Nat| i < length(snapshots({x})) ==> i < length(snapshots({y})) ==> reinterprets<{src}, {dst}>({x}[i], {y}[i])'
        b=f'forall |i: Nat| forall |h: @(i < length(snapshots({x})))| forall |k: @(i < length(snapshots({y})))| reinterprets<{src}, {dst}>(read_at(snapshots({x}), i, h), read_at(snapshots({y}), i, k))'
        s=s.replace(a,b)
    return s
for n in ['isolated','right','fullright','proof5','read5','fullbare']:
    s=exact(read(n)).replace('matches!(self[i]', 'matches!(snap!(self)[i]')
    if 'view_as<' in s:
        s=s.replace('        view_as<[Slot<T>], [T]>(&self, y)','''        let r = &view_as<[Slot<T>], [T]>(&self, y);
        let eq: @(snap!(r) === y) = _;
        let out: @(forall |i: Nat| i < self.len() ==> i < r.len() ==> snap!(self)[i] === Slot::Init(snap!(r)[i])) =
            |i, a, b| {
                let hit = at(i, a, _);
                _
            };
        r''')
    (p/('ex'+n)).write_text(s)
q=P('compiler/crates/driver/tests')
t=(q/'e_trace.rs').read_text().split('    check("isolated"')[0].replace('msg.find("TRACE")','msg.find("error[")')+'''    let example=std::fs::read_to_string(root.join("litmus/partial/finish-slice.accept.prvb")).unwrap();
    for n in ["exisolated","exright","exread5","exproof5","exfullright","exfullbare"] {
        let s=read(n);
        check(n,&s,if n.starts_with("exfull") {&example} else {&ready});
        if n=="exfullright" {
            check("loop",&s,&read("slicetest"));
            check("mut",&s,&read("testloan"));
            let a=s.split("impl<T: ?Discard + ?Send> [Slot<T>] {").next().unwrap();
            let b=s.split("use foundation::mem::{layout_size").nth(1).unwrap();
            check("only_mut",&(a.to_owned()+"use foundation::mem::{layout_size"+b),&example);
        }
    }
}
'''
(q/'e_proved.rs').write_text(t)
