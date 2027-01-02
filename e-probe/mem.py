from pathlib import Path as P
p=P("foundation/mem/mod.prvb")
s=p.read_text()
old=s[s.index('logic fn whole_lens'):s.index('pub fn view_mut_with')]
P("e-probe/oldmem").write_text(old)
lens=old.split('logic fn whole_entry')[0]
entry='logic fn whole_entry'+old.split('logic fn whole_entry')[1].split('pub fn view_mut_from')[0]
view='pub fn view_mut_from'+old.split('pub fn view_mut_from')[1]
lens=lens.replace(') -> @(whole_edit<A, B>(a, |x: Snap<A>| |y: Snap<B>| x === write(y))) {\n    let _same: @(forall |x: Snap<A>| forall |y: Snap<B>| x === write(y) <==> x === write(y)) = _;', '''    post: Snap<A> -> Snap<B> -> Prop,
    law: @(forall |x: Snap<A>| forall |y: Snap<B>| x === write(y) ==> post(x)(y)),
) -> @(whole_edit<A, B>(a, |x: Snap<A>| |y: Snap<B>| x === write(y) && post(x)(y))) {
    let _same: @(forall |x: Snap<A>| forall |y: Snap<B>| (x === write(y) && post(x)(y)) <==> x === write(y)) =
        |x: Snap<A>, y: Snap<B>| {
            let add: @(x === write(y) ==> (x === write(y) && post(x)(y))) = |e| {
                let _p = law(x, y, e);
                _
            };
            _
        };''').replace('x === write(y) <==> x === setter(y)','(x === write(y) && post(x)(y)) <==> x === setter(y)')
entry=entry.replace(') -> @(\n    layout_fits', '''    post: Snap<A> -> Snap<B> -> Prop,
    law: @(forall |x: Snap<A>| forall |y: Snap<B>| x === write(y) ==> post(x)(y)),
) -> @(
    layout_fits''').replace('|y: Snap<B>| a === write(y))','|y: Snap<B>| a === write(y) && post(a)(y))').replace('    let _one:', '''    let _valid = law(a, start, _equal);
    let _one:''').replace('forall |y: Snap<B>| a === write(y) ==> start === y','forall |y: Snap<B>| (a === write(y) && post(a)(y)) ==> start === y').replace('|h: @(a === write(y))| one(start)(y)(logical::trans(first, h))','|h: @(a === write(y) && post(a)(y))| {\n            let eq: @(a === write(y)) = _;\n            one(start)(y)(logical::trans(first, eq))\n        }').replace('&& a === write(y)','&& (a === write(y) && post(a)(y))').replace('forall |z: Snap<B>| a === write(z) ==>','forall |z: Snap<B>| (a === write(z) && post(a)(z)) ==>')
rich=view.replace('pub fn view_mut_from','pub fn view_mut_proved').replace(') -> (out:', '    post: Snap<A> -> Snap<B> -> Prop,\n) -> (out:').replace('    )\n    gives(','''        proof: @(forall |x: Snap<A>| forall |y: Snap<B>| x === write(y) ==> post(x)(y)),
    )
    gives(''').replace('@(snap!(owner) === write(snap!(out)))','@(post(snap!(owner))(snap!(out)))').replace('@(snap!(final!(owner)) === write(snap!(final!(out))))','@(post(snap!(final!(owner)))(snap!(final!(out))))').replace('one, back, front);','one, back, front, post, proof);').replace('one, front))','one, front, post, proof))').replace('|y: Snap<B>| x === write(y)','|y: Snap<B>| x === write(y) && post(x)(y)').replace('&& post(x)(y) ==> post(x)(y)','==> post(x)(y)')
plain=view.split('    let a =')[0]+'''    view_mut_proved<A, B>(&mut owner, start, write, |x: Snap<A>| |y: Snap<B>| x === write(y))
        # (aligned, first, one, back, front, _)
}

'''
p.write_text(s.replace(old,lens+entry+rich+plain))
