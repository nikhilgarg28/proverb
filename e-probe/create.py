from pathlib import Path as P
p=P('e-probe')
read=lambda n:(p/n).read_text()
prefix=read('prefix')
sl=read('theloop').replace(' -> &mut [u32]', '').replace('    a.finish_mut()', '')
ar=sl.replace('fn build(a: &mut [Slot<u32>]) {','fn build<const N: usize>() -> [u32; N] {\n    let mut a: [Slot<u32>; N] = [Slot::Uninit; N];').replace('a.len()', 'N').replace('let xs = foundation::logical::snapshots(snap!(a));','let xs = foundation::mem::elements<Slot<u32>, N>(snap!(a));\n        let _size = foundation::mem::element_count<Slot<u32>, N>(snap!(a));').replace('\n\n}', '\n    a.finish()\n}')
(p/'array').write_text(prefix+ar)
(p/'slice').write_text(prefix+sl)
(p/'loop').write_text(prefix.replace(', trans, sym, subst','')+read('repeat_body'))
