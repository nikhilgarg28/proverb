from pathlib import Path
p=Path('trial-d/base.txt')
s=p.read_text().replace('gives(@(T::opened(snap!(v)) === snap!(p)))','gives(@(T::opened(snap!(v)) === snap!(p)), @(snap!(v) === T::value(snap!(p), h)))')
p.write_text(s)
p=Path('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=Path('trial-d/orig.rs').read_text()
s=s.replace('    proofs: Tokens,','    proofs: Tokens,\n    projections: Tokens,')
s=s.replace('        self.proofs.splice', '''        self.projections.splice(&quote!(
            "let _proj =" [lib] "::logical::congr(" [lib] "::logical::sym(eq), |q: Snap<Self>| q." [path] ");"
        ));
        self.proofs.splice''').replace('        proofs,','        proofs,\n        projections,').replace('out # (eq) =','out # (eq, _value) =').replace('        "out # (eq"', '        [projections] "out # (eq"')
Path('trial-d/proj.rs').write_text(s)
a=s.index('    Some(quote!(\n        [repr]')
s=s[:a]+'''    let wrapper = if name.text(input) == "Wrap" {
        quote!('''+s[s.index('        [public] "fn finish(self)'):s.index('    ))\n}',a)].replace('") } }"','") }"')+'''        )
    } else { Tokens::default() };
'''+s[a:s.index('        [public] "fn finish(self)')]+'''        [wrapper] "}"
'''+s[s.index('    ))\n}',a):]
p.write_text(s)
p=Path('trial-d/manual.prvb')
s=p.read_text().replace('(id, id, sz, al)','let to: @(forall |v: Snap<Self>| reinterprets<Self, Manual>(v, Self::opened(v))) = _;\n        let from: @(forall |v: Snap<Self>| reinterprets<Manual, Self>(Self::opened(v), v)) = _;\n        (to, from, sz, al)')
p.write_text(s)
s=Path('litmus/partial/finish.accept.prvb').read_text()
for i,body in enumerate(['let out # (eq,val) = finish<Point>(p);\n    out','let out # (eq,val) = finish<Point>(p);\n    let _tx = std::logical::congr(val, |v: Snap<Point>| v.x);\n    out','let out # (eq,val) = finish<Point>(p);\n    let _tx = std::logical::congr(std::logical::sym(eq), |v: Snap<PointPartial>| v.x);\n    out','let out # (eq,val) = finish<Point>(p);\n    let _tx: @(snap!(p).x === std::partial::Slot::Init(snap!(out).x)) = std::logical::congr(std::logical::sym(eq), |v: Snap<PointPartial>| v.x);\n    out','let out # (eq,val) = finish<Point>(p);\n    let _tx: @(snap!(out).x === snap!(out).x) = _;\n    out # (prove!(_) by |g: std::proof::Goal| g.substitute().search(names!()))']):
 Path('trial-d/after'+str(i)+'.prvb').write_text(s.replace('    finish(p)','    let q = snap!(p);\n    '+body.replace('snap!(p).x','q.x')))
p=Path('compiler/crates/driver/tests/d_probe.rs')
s=p.read_text()
s=s[:s.index('    for f in')]+'''    for f in ["litmus/partial/finish.accept.prvb","trial-d/wrapper.prvb","trial-d/manual.prvb","trial-d/after0.prvb","trial-d/after1.prvb","trial-d/after2.prvb","trial-d/after3.prvb","trial-d/after4.prvb","trial-d/through.prvb","litmus/partial/drop.accept.prvb","litmus/partial/derive-with-enum-field.accept.prvb"] {
'''+s[s.index('        let out='):]
p.write_text(s)
