from pathlib import Path as P
p=P('e-probe')
read=lambda n:(p/n).read_text()
a=read('writeproofs').replace('decide!(length(snapshots(x)) === 0)', 'is_empty(length(snapshots(x)))')
a=a.replace('open logic fn read_slice<','''open logic fn is_empty(n: Nat) -> bool {
    decide!(n === 0)
}
logic fn empty_test(n: Nat) -> @(is_empty(n) <==> n === 0) {
    prove!(_) by |g: Goal| g.open(names!(is_empty)).check()
}
open logic fn read_slice<''').replace('is_empty(length(snapshots(x))), x, _, full','is_empty(length(snapshots(x))), x, empty_test(length(snapshots(x))), full')
(p/'read5').write_text(a.split('use foundation::mem::{layout_size')[0])
(p/'proof5').write_text(a)
s=read('right')
common='''use foundation::mem::{layout_size, layout_align, layout_fits};
use foundation::logical::{length, snapshots};
'''
def isolate(s):
    forward=s.split('    let forward: ')[1].split(' =\n')[0]
    reverse=s.split('    let reverse: ')[1].split(' =\n')[0]
    return common+'''fn test<T: ?Discard + ?Send>(s: &mut [Slot<T>], start: Snap<[T]>, write: Snap<[T]> -> Snap<[Slot<T>]>) -> &mut [T]
    needs(
        first: @(write(start) === snap!(s)),
        one: @(forall |y: Snap<[T]>| forall |z: Snap<[T]>| write(y) === write(z) ==> y === z),
        forward: '''+forward+''',
        reverse: '''+reverse+''',
    )
{
    view_mut_from<[Slot<T>], [T]>(&mut s, start, write) # (_, first, one, _, _)
}
'''
(p/'isolated').write_text(isolate(s))
(p/'bothbare').write_text(isolate(read('bare')))
(p/'abs').write_text(s.split('    view_mut_from<')[0]+'''    test<T>(&mut s, start, write) # (first, one, forward, reverse)
}
'''+isolate(s)[len(common):])
q=P("compiler/crates/driver/tests")
t=(q/'e_point.rs').read_text().split('    for n in')[0]+'''    for n in ["read5","proof5","isolated","bothbare","abs"] { check(n,&read(n),&ready); }
    let test=read("isolated");
    check("strategy",&test.replace("first, one, _, _","first, one, prove!(_) by |g: Goal| g.check(), prove!(_) by |g: Goal| g.check()"),&ready);
    check("front",&test.replace("        forward:", "        rev: @(forall |y: Snap<[T]>| reinterprets<[T], [Slot<T>]>(y, write(y))),\\n        forward:").replace("one, _, _)","one, rev, _)"),&ready);
    check("back",&test.replace("        forward:", "        fwd: @(forall |y: Snap<[T]>| reinterprets<[Slot<T>], [T]>(write(y), y)),\\n        forward:").replace("one, _, _)","one, _, fwd)"),&ready);
}
'''
(q/'e_pair.rs').write_text(t)
