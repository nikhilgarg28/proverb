def bridge(s):
    s=s.replace('needs(full: @(forall |i: Nat| i < self.len() ==> matches!(snap!(self)[i]', 'needs(ready: @(forall |i: Nat| i < self.len() ==> matches!(self[i]')
    return s.replace('        let x = snap!(self);','''        let full: @(forall |i: Nat| i < self.len() ==> matches!(snap!(self)[i], Slot::Init(_))) =
            |i, h| {
                let _at = ready(i, h);
                _
            };
        let x = snap!(self);''')
for file in ['factored','clean']:
    open('e-probe/'+file+'2','w').write(bridge(open('e-probe/'+file).read()))
p='std/partial.template'
s=open(p).read().replace(open('e-probe/factored').read(),open('e-probe/factored2').read())
open(p,'w').write(s)
p='compiler/crates/driver/tests/slot-image/slice-loop.prvb'
s=open('e-probe/slicetest').read().replace('matches!(snap!(a)[j]', 'matches!(a[j]').replace('    let mut s:','    let mut empty: [Slot<u32>; 0] = [];\n    let zero = &mut build(&mut empty[..]);\n    let mut s:').replace('if r.len() == 2','if zero.len() == 0 && r.len() == 2')
open(p,'w').write(s)
