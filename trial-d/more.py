from pathlib import Path
p=Path('compiler/crates/resolve/src/comparison_derives/partial.rs')
s=p.read_text()
Path('trial-d/orig.rs').write_text(s)
a=s.index('    Some(quote!(\n        [repr]')
s=s[:a]+'''    let wrapper = if name.text(input) == "Wrap" {
        quote!('''+s[s.index('        [public] "fn finish(self)'):s.index('    ))\n}',a)].replace('") } }"','") }"')+'''        )
    } else { Tokens::default() };
'''+s[a:s.index('        [public] "fn finish(self)')]+'''        [wrapper] "}"
'''+s[s.index('    ))\n}',a):]
s=s.replace('self.proofs.splice(&quote!(", _"));','self.proofs.splice(&quote!(", prove!(_) by |g:" [lib] "::proof::Goal| g.substitute().search(names!())"));')
p.write_text(s)
p=Path('trial-d/base.txt')
s=p.read_text().replace('@(matches!(final!(self), Slot::Init(_))),','@(matches!(final!(self), Slot::Init(_))),\n            @(matches!(snap!(final!(self)), Slot::Init(_))),')
p.write_text(s)
s=Path('trial-d/prove.prvb').read_text()
Path('trial-d/asserts.prvb').write_text(s)
Path('trial-d/explicit.prvb').write_text(s.replace('    prove!(Point::full(snap!(p)));','    let h: @(Point::full(snap!(p))) = _;').replace('finish<Point>(p)','finish<Point>(p) # (h)'))
Path('trial-d/plain.prvb').write_text(s.replace('    prove!(Point::full(snap!(p)));','').replace('finish<Point>(p)','finish<Point>(p) # (prove!(_) by |g: std::proof::Goal| g.substitute().search(names!()))'))
Path('trial-d/noafter.prvb').write_text(s.replace('    prove!(Point::full(snap!(p)));','').replace(' gives(@(p.x === 4))',''))
Path('trial-d/wrapper.prvb').write_text(Path('trial-d/loan-min.prvb').read_text().replace('Point','Wrap'))
Path('trial-d/tupleok.prvb').write_text(Path('trial-d/tuple.prvb').read_text().replace('(_, _, _)','let t: @(true) = _; (t, t, t)'))
s=Path('compiler/crates/testkit/tests/partial_layout.rs').read_text().split('fn a_bound_or_handwritten_impl_does_not_supply_layout()')[1].split('r#"')[1].split('"#')[0]
Path('trial-d/manual.prvb').write_text(s)
p=Path('compiler/crates/driver/tests/d_probe.rs')
s=p.read_text().replace('"trial-d/prove.prvb"','"trial-d/asserts.prvb","trial-d/explicit.prvb","trial-d/plain.prvb","trial-d/noafter.prvb","trial-d/wrapper.prvb","trial-d/manual.prvb"').replace('trial-d/tuple.prvb','trial-d/tupleok.prvb')
p.write_text(s)
