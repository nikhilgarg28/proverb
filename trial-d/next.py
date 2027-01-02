from pathlib import Path
p=Path('std/partial.template')
s=p.read_text()
s=s[:s.index('    let write:')]+Path('trial-d/mut0.prvb').read_text().split('same);\n')[-1]+'\n'+s[s.index('#[attr(Erase)]\nfn scalar_images'):]
s=s.replace('use foundation::logical::{subst','use foundation::proof::Goal;\nuse foundation::logical::{subst').replace('let images =','let _images =').replace('let closed =','let _closed =').replace('let full = T::opens','let _full = T::opens')
p.write_text(s)
g=Path('std/partial.prvb').read_text()
Path('trial-d/base.txt').write_text(s[:s.index('#[attr(Erase)]\nfn scalar_images')]+g[g.index('#[attr(Erase)]\nfn scalar_images'):])
p=Path('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=p.read_text().replace('# (up)','# (_up)').replace('# (down)','# (_down)').replace('        "let sz:', '''        "let up: @(forall |v: Snap<Self>|" [relation] "<Self," [partial] ">(v, Self::opened(v))) = _;"
        "let down: @(forall |v: Snap<Self>|" [relation] "<" [partial] ", Self>(Self::opened(v), v)) = _;"
        "let sz:''')
p.write_text(s)
p=Path('compiler/crates/elab/src/from_typed/search.rs')
s=p.read_text().replace('let found = self.solve_in(&context, id, st, &l, a)?;', '''let found = self.solve_in(&context, id, st, &l, a).inspect_err(|_| {
            for (n,b) in &l {
                if let Some(t)=prop_of(b) {eprintln!("FACT {n} {:?}", c::tree::tree(st,t));}
            }
            if let Some(t)=prop_of(a) {eprintln!("FAIL {:?}", c::tree::tree(st,t));}
        })?;''')
p.write_text(s)
p=Path('compiler/crates/driver/tests/d_probe.rs')
s=p.read_text()
s=s[:s.index('    for f in')]+'''    for f in ["trial-d/loan-min.prvb","litmus/partial/finish.accept.prvb","trial-d/generic.prvb","trial-d/prove.prvb","trial-d/size4.prvb","litmus/partial/finish-borrowed.accept.prvb","trial-d/tuple.prvb","trial-d/through.prvb"] {
'''+s[s.index('        let out='):]
p.write_text(s)
s=Path('compiler/crates/driver/tests/partial_finish.rs').read_text()
for i,k in [(1,'tuple'),(2,'through')]: Path('trial-d/'+k+'.prvb').write_text(s.split('r#"')[i].split('"#')[0])
s=Path('trial-d/loan.prvb').read_text()
Path('trial-d/generic.prvb').write_text(s[:s.index('#')]+s[s.index('fn through'):].replace('finish<T>', 'finish'))
s=Path('litmus/partial/finish.accept.prvb').read_text().replace('    finish(p)','    prove!(matches!(snap!(p).x, std::partial::Slot::Init(_)));\n    prove!(Point::full(snap!(p)));\n    finish<Point>(p)')
Path('trial-d/prove.prvb').write_text(s)
