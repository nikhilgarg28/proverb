from pathlib import Path as P
p=P('e-probe')
read=lambda n:(p/n).read_text()
s=read("mut2").split("impl<T:")[1].split("        let after:")[0].replace('slice_values<','read_slice<')
pre='impl<T:'+s
post='''        let post: Snap<[Slot<T>]> -> Snap<[T]> -> Prop =
            |s: Snap<[Slot<T>]>| |v: Snap<[T]>|
                length(snapshots(s)) === length(snapshots(v)) &&
                (forall |i: Nat| i < length(snapshots(s)) ==> i < length(snapshots(v)) ==> s[i] === Slot::Init(v[i])) &&
                (forall |i: Nat| i < length(snapshots(s)) ==> matches!(s[i], Slot::Init(_)));
        let after: @(forall |s: Snap<[Slot<T>]>| forall |v: Snap<[T]>| s === write(v) ==> post(s)(v)) =
            |s: Snap<[Slot<T>]>, v: Snap<[T]>, eq| slice_written<T>(s, v, eq);
        foundation::mem::view_mut_proved<[Slot<T>], [T]>(&mut self, start, write, post) # (_, first, one, _, _, after)
    }
}
'''
for name in ["right","bare"]:
    raw=read(name).split("fn lend<")[1].split("\n{\n")[1].split("    view_mut_from")[0]
    body=''.join("    "+line for line in raw.splitlines(keepends=True))
    (p/("full"+name)).write_text(read('proof5')+pre+body+post)
s=read('slice').replace('fn build(a: &mut [Slot<u32>]) {','fn build(a: &mut [Slot<u32>]) -> &mut [u32] {').replace('\n\n}', '\n    a.finish_mut()\n}').replace('trans, sym, subst','trans, subst')
s+='''\nfn main() -> u32 {
    let mut s: [Slot<u32>; 2] = [Slot::Uninit; 2];
    let r = &mut build(&mut s[..]);
    if r.len() == 2 { r[0] } else { 0 }
}
'''
(p/'slicetest').write_text(s)
