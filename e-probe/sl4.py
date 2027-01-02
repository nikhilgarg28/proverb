from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
s=read("boolread")
wrap='''open logic fn read_slice<T: ?Discard + ?Send>(
    x: Snap<[Slot<T>]>,
    full: @(forall |i: Nat| i < length(snapshots(x)) ==> matches!(x[i], Slot::Init(_))),
) -> Snap<[T]> {
    slice_values<T>(decide!(length(snapshots(x)) === 0), x, _, full)
}
logic fn read_slice_at<T: ?Discard + ?Send>(
    x: Snap<[Slot<T>]>,
    full: @(forall |i: Nat| i < length(snapshots(x)) ==> matches!(x[i], Slot::Init(_))),
    y: Snap<[T]>, selected: @(y === read_slice<T>(x, full)),
) -> @(length(snapshots(y)) === length(snapshots(x)) &&
    (forall |i: Nat| i < length(snapshots(x)) ==> i < length(snapshots(y)) ==> x[i] === Slot::Init(y[i]))) {
    slice_values_at<T>(decide!(length(snapshots(x)) === 0), x, _, full, y, selected)
}

'''
a,b=s.split('impl<T:',1)
s=a+wrap+'impl<T:'+b.replace('slice_values<T>(decide!(length(snapshots(x)) === 0), x, _, full)','read_slice<T>(x, full)').replace('slice_values_at<T>(decide!(length(snapshots(x)) === 0), x, _, full, y, _)','read_slice_at<T>(x, full, y, _)')
(p/'sharedslice').write_text(s)
s=read("layouts")
for name in ["forward","reverse"]:
    first=s.index('        layout_size',s.index('    let '+name))
    end=s.index(' =\n',first)
    body=s[first:end].replace('&&\n','&& (\n')+'))))'
    s=s[:first]+body+s[end:]
(p/'right').write_text(s)
for orig in ['bare','right']:
    a=read(orig)
    x=a.split('fn lend')[0]
    y=a.split('    view_mut_from')[0].split('fn lend')[1]
    for f,dst,src,xx,yy in [('front','T','Slot<T>','write(y)','y'),('back','Slot<T>','T','y','write(y)')]:
        head='''#[attr(Erase)]
fn witness<T: ?Discard + ?Send>(write: Snap<[T]> -> Snap<[Slot<T>]>)
    needs(@(forall |y: Snap<[T]>| reinterprets<['''+src+'''], ['''+dst+''']>('''+xx+''', '''+yy+''')))
{}
'''
        (p/(orig+f)).write_text(x+head+'fn lend'+y.split(" -> (r: &mut [T])")[0]+' {\n'+y.split('\n{\n')[1]+'    witness<T>(write);\n}\n')
s=read('mut2').split('impl<T:')[0].replace('slice_values','read_slice')
(p/'writeproofs').write_text(read('sharedslice')+read('right').split('fn lend')[0].replace('use foundation::mem::{map_slice, map_slice_at, USIZE_MAX};','').replace('use foundation::logical::{length, snapshots};','')+s)
q=P("compiler/crates/driver/tests")
t=(q/'e_cases.rs').read_text().split('    for n in')[0].replace('use foundation::mem::{same_array, view_mut_from};','use foundation::mem::view_mut_from;').replace('use foundation::logical::trans;', '')+'''    for n in ["sharedslice","writeproofs","right","rightback","rightfront","barefront","bareback"] { check(n,&read(n),&ready); }
}
'''
t=t.replace('    let base=base+extra;', '''    let base=if base.contains("fn written_slots") {base} else {base+"\\nuse foundation::logical::trans;\\n"};
    let base=base+extra;''')
(q/'e_point.rs').write_text(t)
