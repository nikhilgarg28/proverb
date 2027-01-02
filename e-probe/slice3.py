from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
s=read('stdslice')
s=s.replace('    x: Snap<[Slot<T>]>,','''    zero: bool, x: Snap<[Slot<T>]>,
    test: @(zero <==> length(snapshots(x)) === 0),''').replace('if decide!(length(snapshots(x)) === 0)','if zero').replace('let branch: @(decide!(length(snapshots(x)) === 0)','let branch: @(zero').replace('slice_values<T>(x, full)', 'slice_values<T>(zero, x, test, full)').replace('        let y = slice_values<T>(zero, x, test, full);','''        let z = decide!(length(snapshots(x)) === 0);
        let test: @(z <==> length(snapshots(x)) === 0) = _;
        let y = slice_values<T>(z, x, test, full);''').replace('slice_values_at<T>(x, full, y, _)','slice_values_at<T>(z, x, test, full, y, _)')
s=s.replace('        let zero: @(length(', '        let nil_size: @(length(').replace('                let at: @(y[i] === f(x[i])) = _;','                let at: @(y[i] === f(x[i])) = every(i, a, _b);').replace('        let point:', '''        let every: @(forall |i: Nat| i < length(snapshots(x)) ==> i < length(snapshots(y)) ==> y[i] === f(x[i])) = _;
        let point:''')
s=s.replace('        let z = decide!(length(snapshots(x)) === 0);','        let z: bool = decide!(length(snapshots(x)) === 0);')
(p/'boolread').write_text(s)
a,b=s.split('impl<T:',1)
(p/'boolonly').write_text(a)
s=read('paired').replace('needs(@(wrap<T>', 'needs(first: @(wrap<T>').replace('(&mut s, start, write)\n','(&mut s, start, write) # (_, first, one, _, _)\n')
(p/'bare').write_text(s)
s='use foundation::mem::{layout_size, layout_align, layout_fits};\n'+s
for src,dst in [('Slot<T>','T'),('T','Slot<T>')]:
    name="forward" if dst=="T" else "reverse"
    s=s.replace('let '+name+': @(forall |y: Snap<[T]>| length(', 'let '+name+''': @(forall |y: Snap<[T]>|
        layout_size<'''+src+'''>() === layout_size<'''+dst+'''>() &&
        layout_align<'''+src+'''>() === layout_align<'''+dst+'''>() &&
        (layout_fits<'''+src+'''>() ==> layout_fits<'''+dst+'''>()) &&
        length(''')
(p/'layouts').write_text(s)
s=s.replace('let _at = front_at(y);','let _at = front_at(y);').replace('    view_mut_from<','''    let accept: @(forall |y: Snap<[T]>| reinterprets<[Slot<T>], [T]>(write(y), y)) = _;
    let return_image: @(forall |y: Snap<[T]>| reinterprets<[T], [Slot<T>]>(y, write(y))) = _;
    view_mut_from<''').replace('one, _, _)', 'one, return_image, accept)')
(p/'needlaws').write_text(s)
q=P('compiler/crates/driver/tests')
t=(q/'e_cases.rs').read_text().split('    for n in')[0]+'''    for n in ["bare","layouts","needlaws","boolonly","boolread"] { check(n,&read(n),&ready); }
    let simp=read("boolonly").replace("if zero {","if zero {").replace("zero <==> length(snapshots(x)) === 0","zero === decide!(length(snapshots(x)) === 0)");
    check("simp",&simp,&ready);
}
'''
(q/'e_length.rs').write_text(t)
