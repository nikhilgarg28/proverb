# n3.txt: what a write and a take do to the records of one block, and to all
s=open('/tmp/m4atom2/std/arcs.prvb').read()
def cut(a,b):
    i=s.index(a); j=s.index(b,i); return s[i:j]
body=cut('pub logic fn one_put(','pub logic fn with_count(')+cut('// What a write leaves in its own block, and in the others.','// The books with the first owner, once')+cut('pub logic fn one_out(','pub logic fn no_count(')+cut('// Taking the record changes only its own block.','logic fn end_books(')
body=body.replace('q: Info','f0: Loc -> Option<Rec>').replace('q.recs','f0').replace('put_here(v, q,','put_here(v, f0,').replace('out_here(v, q,','out_here(v, f0,')
body=body.replace('|f: Loc -> Option<Rec>| f(l)','|z: Loc -> Option<Rec>| z(l)')
out="""
// ---- One block's records after a write and after a take. ----

"""+body+"""
// ---- What a change to one block does to all of them. ----

// Whoever has `p` knows that the block is as `x` says.
pub logic fn told(p: Part, x: Info) -> Prop {
    forall |b: Option<Block>| forall |r: Loc -> Option<Rec>| forall |f: Part| Part::keeps(b, r, mix(p, f)) ==> shaped(b, x) && r === x.recs
}
pub logic fn shaped(b: Option<Block>, x: Info) -> Prop { match b { Option::None => true === false, Option::Some(c) => c.live === true && c.size === x.size && c.align === x.align } }

pub logic fn sole_told(n: Nat, x: Info, d: Part) -> @(told(mix(sole(n, x), d), x)) {
    let out: @(forall |b: Option<Block>| forall |r: Loc -> Option<Rec>| forall |f: Part| Part::keeps(b, r, mix(mix(sole(n, x), d), f)) ==> shaped(b, x) && r === x.recs) =
        |b: Option<Block>| |r: Loc -> Option<Rec>| |f: Part| |k: @(Part::keeps(b, r, mix(mix(sole(n, x), d), f)))| {
            let k1 = subst(mix_assoc(sole(n, x), d, f), |z: Part| Part::keeps(b, r, z), k);
            let some = { let no: @(Lying::Count(n, x) !== Lying::None) = _; let q: @(!((sole(n, x)).only === Lying::None && (sole(n, x)).owners === Many::None && (sole(n, x)).strong === Lying::None && (sole(n, x)).weak === Lying::None)) = _; q };
            let l = learn(b, r, mix(sole(n, x), mix(d, f)), |c: Block| r === x.recs && c.live === true && c.size === x.size && c.align === x.align, not_blank(sole(n, x), some, mix(d, f)),
                |z: Block| |i0: Info| |p: Option<Nat>| |n0: Nat| |m0: Nat| |s: @(state(z, r, mix(sole(n, x), mix(d, f)), i0, p, n0, m0))| sole_state(x, n, z, r, mix(d, f), i0, p, n0, m0, s), k1);
            on_shaped(b, r, x, l)
        };
    out
}
pub logic fn on_shaped(b: Option<Block>, r: Loc -> Option<Rec>, x: Info, h: @(on(b, |c: Block| r === x.recs && c.live === true && c.size === x.size && c.align === x.align))) -> @(shaped(b, x) && r === x.recs) {
    match b {
        Option::None => { let no: @(true === false) = h; unreachable(_) },
        Option::Some(c) => { let e: @(r === x.recs && c.live === true && c.size === x.size && c.align === x.align) = h; let w: @(c.live === true && c.size === x.size && c.align === x.align) = _; _ },
    }
}
pub logic fn alone_told(n: Nat, x: Info) -> @(told(sole(n, x), x)) { subst(mix_blank(sole(n, x)), |z: Part| told(z, x), sole_told(n, x, blank())) }

// Where a value of `T` fits, and where nothing of `f` has to be ended before a write.
pub logic fn fit_in<T: ?Discard + ?Send>(x: Info, a: Loc) -> Prop {
    a.addr().off + layout_size<T>() <= x.size && multiple(a.addr().off, layout_align<T>()) && block_aligned(x.align, layout_align<T>())
}
pub logic fn free_at(f: Loc -> Option<Rec>, a: Loc, size: Nat) -> Prop {
    forall |b: Loc| forall |r: Rec| f(b) === Option::Some(r) && store_hits(a, size, b, r.width) === true ==> r.copyable === true
}
logic fn room_from<T: ?Discard + ?Send>(b: Option<Block>, x: Info, a: Loc, s: @(shaped(b, x)), h: @(fit_in<T>(x, a))) -> @(room<T>(b, a)) {
    match b {
        Option::Some(c) => {
            let e: @(c.live === true && c.size === x.size && c.align === x.align) = s;
            let q: @(a.addr().off + layout_size<T>() <= x.size && multiple(a.addr().off, layout_align<T>()) && block_aligned(x.align, layout_align<T>())) = h;
            let al: @(block_aligned(c.align, layout_align<T>())) = { let o: @(x.align === c.align) = _; let y: @(block_aligned(x.align, layout_align<T>())) = _; subst(o, |n: Nat| block_aligned(n, layout_align<T>()), y) };
            let w: @(c.live === true && a.addr().off + layout_size<T>() <= c.size && multiple(a.addr().off, layout_align<T>()) && block_aligned(c.align, layout_align<T>())) = _;
            w
        },
        Option::None => { let no: @(true === false) = s; unreachable(_) },
    }
}
logic fn clear_from(v: View, f: Loc -> Option<Rec>, a: Loc, size: Nat, e: @(inside(v.recs, a.addr().blk) === f), h: @(free_at(f, a, size))) -> @(clear(v, a, size)) {
    let all: @(forall |b: Loc| forall |r: Rec| f(b) === Option::Some(r) && store_hits(a, size, b, r.width) === true ==> r.copyable === true) = h;
    clear_of(v, a, size, |b: Loc| |r: Rec| |k: @((v.recs)(b) === Option::Some(r) && store_hits(a, size, b, r.width) === true)| {
        let hit: @(store_hits(a, size, b, r.width) === true) = _;
        let same_block = hits_inside(a, size, b, r.width, hit);
        let i = inside_in(v.recs, a.addr().blk, b, sym(same_block));
        let c = congr(e, |z: Loc -> Option<Rec>| z(b));
        let s: @((v.recs)(b) === Option::Some(r)) = _;
        let there: @(f(b) === Option::Some(r)) = trans(sym(c), trans(i, s));
        all(b)(r)(_)
    })
}

pub logic fn put_books<T: ?Discard + ?Send>(v: View, a: Loc, p: Part, q: Part, x: Info, g: Loc -> Option<Rec>, rc: Rec, rest: Parts,
    t: @(told(p, x)), ch: @(changes(p, q, x.recs, g)), to: @(one_put(x.recs, a, rc) === g), rm: @(fit_in<T>(x, a)), cl: @(free_at(x.recs, a, layout_size<T>())), k: @(all_keep(v, merge(one(a.addr().blk, p), rest))))
    -> @(room<T>((v.blocks)(a.addr().blk), a) && clear(v, a, layout_size<T>()) && all_keep(written(v, a, rc), merge(one(a.addr().blk, q), rest))) {
    let i = a.addr().blk;
    let all: @(forall |j: Nat| Part::keeps((v.blocks)(j), inside(v.recs, j), (merge(one(i, p), rest).at)(j))) = k;
    let here = at_block(v, i, p, rest, k);
    let tt: @(forall |b: Option<Block>| forall |r: Loc -> Option<Rec>| forall |f: Part| Part::keeps(b, r, mix(p, f)) ==> shaped(b, x) && r === x.recs) = t;
    let kn = tt((v.blocks)(i))(inside(v.recs, i))((rest.at)(i))(here);
    let sh: @(shaped((v.blocks)(i), x)) = _;
    let rs: @(inside(v.recs, i) === x.recs) = _;
    let ok_room = room_from<T>((v.blocks)(i), x, a, sh, rm);
    let ok_clear = clear_from(v, x.recs, a, layout_size<T>(), rs, cl);
    let there = trans(put_block(v, x.recs, a, rc, rs), to);
    let k1 = subst(rs, |z: Loc -> Option<Rec>| Part::keeps((v.blocks)(i), z, mix(p, (rest.at)(i))), here);
    let k2 = changes_at(p, q, x.recs, g, ch, (v.blocks)(i), (rest.at)(i), k1);
    let mid = subst(sym(there), |z: Loc -> Option<Rec>| Part::keeps((v.blocks)(i), z, mix(q, (rest.at)(i))), k2);
    let out: @(forall |j: Nat| Part::keeps((written(v, a, rc).blocks)(j), inside(written(v, a, rc).recs, j), (merge(one(i, q), rest).at)(j))) = |j: Nat| {
        if d: decide!(i === j) {
            let w = subst(sym(mine(i, q, rest)), |s: Part| Part::keeps((v.blocks)(i), inside(written(v, a, rc).recs, i), s), mid);
            let ij: @(i === j) = _;
            subst(ij, |s: Nat| Part::keeps((v.blocks)(s), inside(written(v, a, rc).recs, s), (merge(one(i, q), rest).at)(s)), w)
        } else {
            let z = subst(theirs(i, p, q, rest, j, _), |s: Part| Part::keeps((v.blocks)(j), inside(v.recs, j), s), all(j));
            subst(sym(put_others(v, a, rc, j, _)), |s: Loc -> Option<Rec>| Part::keeps((v.blocks)(j), s, (merge(one(i, q), rest).at)(j)), z)
        }
    };
    let last: @(all_keep(written(v, a, rc), merge(one(i, q), rest))) = out;
    _
}

pub logic fn out_books<T: ?Discard + ?Send>(v: View, a: Loc, p: Part, q: Part, x: Info, g: Loc -> Option<Rec>, rc: Rec, rest: Parts,
    t: @(told(p, x)), ch: @(changes(p, q, x.recs, g)), to: @(one_out(x.recs, a) === g), rm: @(fit_in<T>(x, a)), at: @((x.recs)(a) === Option::Some(rc)), k: @(all_keep(v, merge(one(a.addr().blk, p), rest))))
    -> @(room<T>((v.blocks)(a.addr().blk), a) && (v.recs)(a) === Option::Some(rc) && all_keep(removed(v, a), merge(one(a.addr().blk, q), rest))) {
    let i = a.addr().blk;
    let all: @(forall |j: Nat| Part::keeps((v.blocks)(j), inside(v.recs, j), (merge(one(i, p), rest).at)(j))) = k;
    let here = at_block(v, i, p, rest, k);
    let tt: @(forall |b: Option<Block>| forall |r: Loc -> Option<Rec>| forall |f: Part| Part::keeps(b, r, mix(p, f)) ==> shaped(b, x) && r === x.recs) = t;
    let kn = tt((v.blocks)(i))(inside(v.recs, i))((rest.at)(i))(here);
    let sh: @(shaped((v.blocks)(i), x)) = _;
    let rs: @(inside(v.recs, i) === x.recs) = _;
    let ok_room = room_from<T>((v.blocks)(i), x, a, sh, rm);
    let seen: @((v.recs)(a) === Option::Some(rc)) = trans(sym(inside_in(v.recs, i, a, _)), trans(congr(rs, |z: Loc -> Option<Rec>| z(a)), at));
    let there = trans(out_block(v, x.recs, a, rs), to);
    let k1 = subst(rs, |z: Loc -> Option<Rec>| Part::keeps((v.blocks)(i), z, mix(p, (rest.at)(i))), here);
    let k2 = changes_at(p, q, x.recs, g, ch, (v.blocks)(i), (rest.at)(i), k1);
    let mid = subst(sym(there), |z: Loc -> Option<Rec>| Part::keeps((v.blocks)(i), z, mix(q, (rest.at)(i))), k2);
    let out: @(forall |j: Nat| Part::keeps((removed(v, a).blocks)(j), inside(removed(v, a).recs, j), (merge(one(i, q), rest).at)(j))) = |j: Nat| {
        if d: decide!(i === j) {
            let w = subst(sym(mine(i, q, rest)), |s: Part| Part::keeps((v.blocks)(i), inside(removed(v, a).recs, i), s), mid);
            let ij: @(i === j) = _;
            subst(ij, |s: Nat| Part::keeps((v.blocks)(s), inside(removed(v, a).recs, s), (merge(one(i, q), rest).at)(s)), w)
        } else {
            let z = subst(theirs(i, p, q, rest, j, _), |s: Part| Part::keeps((v.blocks)(j), inside(v.recs, j), s), all(j));
            subst(sym(out_others(v, a, j, _)), |s: Loc -> Option<Rec>| Part::keeps((v.blocks)(j), s, (merge(one(i, q), rest).at)(j)), z)
        }
    };
    let last: @(all_keep(removed(v, a), merge(one(i, q), rest))) = out;
    _
}

// ---- The four kinds of access, from a change to one block. ----

pub logic fn put_plain<T: ?Discard + ?Send>(a: Loc, w: Snap<T>, cp: bool, p: Part, q: Part, x: Info, g: Loc -> Option<Rec>,
    t: @(told(p, x)), ch: @(changes(p, q, x.recs, g)), to: @(one_put(x.recs, a, rec_of<T>(w, cp)) === g), rm: @(fit_in<T>(x, a)), cl: @(free_at(x.recs, a, layout_size<T>())), kp: @(keeps<Counted>(one(a.addr().blk, q), a, cp)))
    -> @(stores<Counted, T>(one(a.addr().blk, p), a, w, cp, one(a.addr().blk, q))) {
    stores_by<Counted, T>(one(a.addr().blk, p), a, w, cp, one(a.addr().blk, q), kp, |v: View| |rest: Parts| |k: @(all_keep(v, merge(one(a.addr().blk, p), rest)))|
        put_books<T>(v, a, p, q, x, g, rec_of<T>(w, cp), rest, t, ch, to, rm, cl, k))
}
pub logic fn take_plain<T: ?Discard + ?Send>(a: Loc, w: Snap<T>, cp: bool, p: Part, q: Part, x: Info, g: Loc -> Option<Rec>,
    t: @(told(p, x)), ch: @(changes(p, q, x.recs, g)), to: @(one_out(x.recs, a) === g), rm: @(fit_in<T>(x, a)), at: @((x.recs)(a) === Option::Some(rec_of<T>(w, cp))))
    -> @(takes<Counted, T>(one(a.addr().blk, p), a, w, cp, one(a.addr().blk, q))) {
    takes_by<Counted, T>(one(a.addr().blk, p), a, w, cp, one(a.addr().blk, q), |v: View| |rest: Parts| |k: @(all_keep(v, merge(one(a.addr().blk, p), rest)))|
        out_books<T>(v, a, p, q, x, g, rec_of<T>(w, cp), rest, t, ch, to, rm, at, k))
}
// A count begins with `d` lying there, and `y` stays with the writer.
pub logic fn begin_count(a: Loc, w: Word, p: Part, y: Part, d: Part, x: Info, g: Loc -> Option<Rec>,
    t: @(told(p, x)), ch: @(changes(p, mix(y, d), x.recs, g)), to: @(one_put(x.recs, a, atomic_rec<usize>()) === g), rm: @(fit_in<usize>(x, a)), cl: @(free_at(x.recs, a, layout_size<usize>())),
    lies: @(lies_at(a, w, one(a.addr().blk, d))), no: @(!claims(d)))
    -> @(begins<Counted, usize>(one(a.addr().blk, p), a, w, one(a.addr().blk, d), one(a.addr().blk, y))) {
    let i = a.addr().blk;
    begins_by<Counted, usize>(one(i, p), a, w, one(i, d), one(i, y), lies, bare_may<Counted>(one(i, d), free_of(i, d, no)), |v: View| |rest: Parts| |k: @(all_keep(v, merge(one(i, p), rest)))| {
        let b = put_books<usize>(v, a, p, mix(y, d), x, g, atomic_rec<usize>(), rest, t, ch, to, rm, cl, k);
        let l: @(all_keep(written(v, a, atomic_rec<usize>()), merge(one(i, mix(y, d)), rest))) = _;
        let m: @(all_keep(written(v, a, atomic_rec<usize>()), merge(merge(one(i, y), one(i, d)), rest))) = subst(sym(at_one(i, y, d)), |s: Parts| all_keep(written(v, a, atomic_rec<usize>()), merge(s, rest)), l);
        _
    })
}
"""
open('n3.txt','w').write(out)
