from pathlib import Path as P
p=P("e-probe")
read=lambda n:(p/n).read_text()
for name in ["array2","loop2"]:
    s=read(name)
    i=s.index("        let next:")
    j=s.index(";",s.index("extended(xs",i))+1
    k=s.index("extended(xs",i)
    w="v" if name=="array2" else "here"
    s=s[:i]+'''        let earlier: @(forall |j: Nat| j < i ==> forall |b: @(j < length(xs))| read_at(xs, j, b) === v) =
            |j, h, b| prefix(j, h, _);
        let longer = '''+s[k:j].replace('hi, prefix','hi, earlier')+'\n'+s[i:k]+'''|j, h, k| longer(j, h, _);'''+s[j:]
    (p/(name+"a")).write_text(s)
    (p/(name+"b")).write_text(s.replace('|j, h, k| longer(j, h, _);','''|j, h, k| {
                let _hit = longer(j, h, _);
                _
            };'''))
s=read('hand').replace('forall |q: @(j < 3)|','j < 3 ==>').replace('forall |q: @(i < 3)|','i < 3 ==>').replace('forall |q: @(k < 3)|','k < 3 ==>')
(p/'manual').write_text(s)
s=read("newwrite").replace('    view_mut_from<','''    let forward: @(forall |y: Snap<[T]>| length(snapshots(y)) === length(snapshots(write(y))) &&
        (forall |i: Nat| i < length(snapshots(write(y))) ==> i < length(snapshots(y)) ==> reinterprets<Slot<T>, T>(write(y)[i], y[i]))) =
        |y: Snap<[T]>| {
            let _at = front_at(y);
            let _len = points(y);
            _
        };
    let reverse: @(forall |y: Snap<[T]>| length(snapshots(write(y))) === length(snapshots(y)) &&
        (forall |i: Nat| i < length(snapshots(y)) ==> i < length(snapshots(write(y))) ==> reinterprets<T, Slot<T>>(y[i], write(y)[i]))) =
        |y: Snap<[T]>| {
            let _at = back_at(y);
            let _len = points(y);
            _
        };
    view_mut_from<''')
(p/'paired').write_text(s)
s=read('newread').replace('let eq = trans(selected, chosen);','let eq: @(y === map_slice<Slot<T>, T>(x, f, bound)) = trans(selected, chosen);')
s=s.replace('open logic fn slice_values<T: ?Discard + ?Send>(\n', 'open logic fn slice_values<T: ?Discard + ?Send>(\n    n: Nat,\n').replace('    if decide!(length(snapshots(x)) === 0) {','    if decide!(n === 0) {',1).replace('    full: @(forall |i: Nat| i < length(snapshots(x)) ==> matches!(x[i], Slot::Init(_))),\n) -> Snap<[T]>','    full: @(forall |i: Nat| i < length(snapshots(x)) ==> matches!(x[i], Slot::Init(_))),\n    size: @(n === length(snapshots(x))),\n) -> Snap<[T]>')
s=s.replace('slice_values<T>(x, full)','slice_values<T>(length(snapshots(x)), x, full, _)')
s=s.replace('logic fn slice_values_at<T: ?Discard + ?Send>(\n','logic fn slice_values_at<T: ?Discard + ?Send>(\n    n: Nat,\n').replace('    y: Snap<[T]>, selected:', '    size: @(n === length(snapshots(x))), y: Snap<[T]>, selected:').replace('decide!(length(snapshots(x)) === 0)','decide!(n === 0)').replace('slice_values<T>(length(snapshots(x)), x, full, _)','slice_values<T>(n, x, full, size)',2).replace('slice_values_at<T>(x, full, y, _)','slice_values_at<T>(length(snapshots(x)), x, full, _, y, _)')
(p/'nread').write_text(s)
s=read("newread").replace('    y: Snap<[T]>, selected: @(y === slice_values<T>(x, full)),','').replace('    let chosen: @(slice_values<T>(x, full) === map_slice','    let eq: @(slice_values<T>(x, full) === map_slice').replace('        let eq = trans(selected, chosen);','').replace('slice_values_at<T>(x, full, y, _)','slice_values_at<T>(x, full)')
a,b=s.split("impl<T:",1)
import re
(p/'directread').write_text(re.sub(r'\by\b','slice_values<T>(x, full)',a)+'impl<T:'+b)
