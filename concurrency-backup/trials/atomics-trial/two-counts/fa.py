s='''
// ---- Reading the value. ----

logic fn value_there<T: ?Discard + ?Send>(l: Loc, a: Loc, s: Snap<Owns<T>>, e: @(l === a.elem<u8>(front<T>())), ok: @(Owns::holds(s, a))) -> @(may_read<T, Parts, Counted, Loc, Owns<T>>(s, a, l, s.s.value)) {
    let f0: @(fine<T>(a, s.s)) = ok;
    let f: @(unfold!(fine<T>(a, s.s))) = f0;
    let k = plan<T>(a, s.s);
    let j = lent(k);
    let c = on_complete(k, held_in(k), _);
    let at: @((j.recs)(spot(k)) === Option::Some(rec_of<T>(s.s.value, copyable<T>()))) = _;
    let o = offs(k, _);
    let r = sane_room(k, _);
    let w: @(k.held.width === layout_size<T>()) = record_width<T>(s.s.value, copyable<T>());
    let u = front_aligned<T>();
    let o1: @(spot(k).addr().off === front<T>()) = _;
    let m: @(multiple(spot(k).addr().off, layout_align<T>())) = subst(sym(o1), |z: Nat| multiple(z, layout_align<T>()), _);
    let o3: @(spot(k).addr().off === k.off) = _;
    let b0: @(k.off + k.held.width <= k.size) = _;
    let b1: @(spot(k).addr().off + k.held.width <= k.size) = subst(sym(o3), |z: Nat| z + k.held.width <= k.size, b0);
    let b2: @(spot(k).addr().off + layout_size<T>() <= j.size) = subst(w, |z: Nat| spot(k).addr().off + z <= k.size, b1);
    let fit: @(fit_in<T>(j, spot(k))) = fits_there<T>(j, spot(k), b2, m, _);
    let g: @(reads<Counted, T>(own(k, owner(j)), spot(k), s.s.value, copyable<T>())) = reads_here<T>(owner(j), j, spot(k), s.s.value, copyable<T>(), owner_sees(j, spot(k), rec_of<T>(s.s.value, copyable<T>()), at), fit);
    let h: @(reads<Counted, T>(Owns::stake(s, a), l, s.s.value, copyable<T>())) = subst(sym(e), |z: Loc| reads<Counted, T>(Owns::stake(s, a), z, s.s.value, copyable<T>()), g);
    may_read_of<T, Parts, Counted, Loc, Owns<T>>(s, a, l, s.s.value, h)
}

fn owner_get<T: ?Discard + ?Send, a: Loc>(p: Ptr<usize>, c: &Claim<Counted, Loc, Owns<T>, a>) -> (e: &T) needs(at: @(p.loc() === a)) gives(@(snap!(e) === c.state.s.value)) {
    let ok = valid(&c);
    let inside = owner_inside<T>(a, c.state, ok);
    let v = owner_value<T, a>(p, &c);
    let r = value_there<T>(v.loc(), a, c.state, _, ok);
    foundation::corp::borrow(v, &c, c.state.s.value)
}

// ---- Handles that don't keep the value. ----

logic fn moved_up(l: Loc, l2: Loc, x: Parts, y: Parts, free: Loc -> Parts, e: @(l2 === l), g: @(y === x), h: @(steps_at<Counted, usize>(x, l)), k: @(steps<Counted>(l, x, none(), free(l), no_more(), more_of(l.addr().blk), more_of(l.addr().blk), |v: Nat| up(v))))
    -> @(steps_at<Counted, usize>(y, l2) && steps<Counted>(l2, y, none(), free(l2), no_more(), more_of(l2.addr().blk), more_of(l2.addr().blk), |v: Nat| up(v))) {
    let h1 = subst(sym(g), |z: Parts| steps_at<Counted, usize>(z, l), h);
    let k1 = subst(sym(g), |z: Parts| steps<Counted>(l, z, none(), free(l), no_more(), more_of(l.addr().blk), more_of(l.addr().blk), |v: Nat| up(v)), k);
    let h2 = subst(sym(e), |z: Loc| steps_at<Counted, usize>(y, z), h1);
    let k2 = subst(sym(e), |z: Loc| steps<Counted>(z, y, none(), free(z), no_more(), more_of(z.addr().blk), more_of(z.addr().blk), |v: Nat| up(v)), k1);
    _
}
logic fn waits_is<T: ?Discard + ?Send>(x: Snap<Waits<T>>, s: Snap<Contents<T>>, e: @(x === waits<T>(s))) -> @(x.s === s) { let i: @(waits<T>(s).s === s) = _; trans(congr(e, |z: Snap<Waits<T>>| z.s), i) }
logic fn unnamed_at(l: Loc) -> Parts { one(l.addr().blk, unnamed()) }
logic fn owner_waits<T: ?Discard + ?Send>(l: Loc, a: Loc, s: Snap<Contents<T>>, x: Parts, e: @(l === second(a)), ok: @(fine<T>(a, s)), is: @(x === own(plan<T>(a, s), owner(lent(plan<T>(a, s))))))
    -> @(steps_at<Counted, usize>(x, l) && steps<Counted>(l, x, none(), unnamed_at(l), no_more(), more_of(l.addr().blk), more_of(l.addr().blk), |v: Nat| up(v))
        && exchanges<Counted>(merge(x, unnamed_at(l)), merge(x, own(plan<T>(a, s), weak(left(plan<T>(a, s))))))) {
    let f: @(unfold!(fine<T>(a, s))) = ok;
    let k = plan<T>(a, s);
    let j = lent(k);
    let at: @((j.recs)(second(a)) === Option::Some(atomic_rec<usize>())) = second_there<T>(a, s, ok, held_in(k));
    let same: @(second(a) === second(j.strong)) = _;
    let h: @(steps_at<Counted, usize>(one(second(a).addr().blk, owner(j)), second(a))) = steps_here(owner(j), j, second(a), owner_sees(j, second(a), atomic_rec<usize>(), at));
    let u: @(steps<Counted>(second(a), one(second(a).addr().blk, owner(j)), none(), unnamed_at(second(a)), no_more(), more_of(second(a).addr().blk), more_of(second(a).addr().blk), |v: Nat| up(v))) = downgrade_steps(second(a), j, same);
    let b: @(x === one(second(a).addr().blk, owner(j))) = is;
    let m = moved_up(second(a), l, one(second(a).addr().blk, owner(j)), x, |z: Loc| unnamed_at(z), e, b, h, u);
    let c: @(shell(j) === left(k)) = shell_left(k, held_in(k), _);
    let n: @(exchanges<Counted>(merge(own(k, owner(j)), unnamed_at(second(a))), merge(own(k, owner(j)), own(k, weak(left(k)))))) = named(a.addr().blk, j, left(k), c);
    let n1 = subst(sym(is), |z: Parts| exchanges<Counted>(merge(z, unnamed_at(second(a))), merge(z, own(k, weak(left(k))))), n);
    let n2 = subst(sym(e), |z: Loc| exchanges<Counted>(merge(x, unnamed_at(z)), merge(x, own(k, weak(left(k))))), n1);
    _
}
logic fn wait_again<T: ?Discard + ?Send>(l: Loc, a: Loc, s: Snap<Contents<T>>, x: Parts, e: @(l === second(a)), ok: @(fine<T>(a, s)), is: @(x === own(plan<T>(a, s), weak(left(plan<T>(a, s))))))
    -> @(steps_at<Counted, usize>(x, l) && steps<Counted>(l, x, none(), unnamed_at(l), no_more(), more_of(l.addr().blk), more_of(l.addr().blk), |v: Nat| up(v))
        && exchanges<Counted>(merge(x, unnamed_at(l)), merge(x, own(plan<T>(a, s), weak(left(plan<T>(a, s))))))) {
    let f: @(unfold!(fine<T>(a, s))) = ok;
    let k = plan<T>(a, s);
    let j = left(k);
    let at: @((j.recs)(second(a)) === Option::Some(atomic_rec<usize>())) = second_there<T>(a, s, ok, Option::None);
    let same: @(second(a) === second(j.strong)) = _;
    let h: @(steps_at<Counted, usize>(one(second(a).addr().blk, weak(j)), second(a))) = steps_here(weak(j), j, second(a), weak_sees(j, second(a), atomic_rec<usize>(), at));
    let u: @(steps<Counted>(second(a), one(second(a).addr().blk, weak(j)), none(), unnamed_at(second(a)), no_more(), more_of(second(a).addr().blk), more_of(second(a).addr().blk), |v: Nat| up(v))) = again_steps(second(a), j, same);
    let b: @(x === one(second(a).addr().blk, weak(j))) = is;
    let m = moved_up(second(a), l, one(second(a).addr().blk, weak(j)), x, |z: Loc| unnamed_at(z), e, b, h, u);
    let n: @(exchanges<Counted>(merge(own(k, weak(j)), unnamed_at(second(a))), merge(own(k, weak(j)), own(k, weak(j))))) = named_again(a.addr().blk, j);
    let n1 = subst(sym(is), |z: Parts| exchanges<Counted>(merge(z, unnamed_at(second(a))), merge(z, own(k, weak(j)))), n);
    let n2 = subst(sym(e), |z: Loc| exchanges<Counted>(merge(x, unnamed_at(z)), merge(x, own(k, weak(j)))), n1);
    _
}
'''
def more(pre,G,stk,lem):
    return '''
fn %s_waits<T: ?Discard + ?Send, a: Loc, x: Parts>(p: Ptr<usize>, c: &Claim<Counted, Loc, %s<T>, a>) -> (r: Claim<Counted, Loc, Waits<T>, a>)
    needs(at: @(p.loc() === a), is: @(%s::stake(c.state, a) === x), &Abort)
    gives(@(r.state.s === c.state.s))
{
    let s = c.state.s;
    let ok = valid(&c);
    let inside = %s_inside<T>(a, c.state, ok);
    let q = %s_second<T, a>(p, &c);
    let w = %s<T>(q.loc(), a, s, x, _, ok, sym(is));
    let got = count_up<x>(q, &holding_of<Parts, Counted, Loc, %s<T>, x, a>(&c), unnamed_at(q.loc()));
    let named = exchange_beside<Parts, Counted, x, { unnamed_at(q.loc()) }>(&holding_of<Parts, Counted, Loc, %s<T>, x, a>(&c), got, own(plan<T>(a, s), weak(left(plan<T>(a, s)))), _);
    let r = claim_of<Parts, Counted, Loc, Waits<T>, { own(plan<T>(a, s), weak(left(plan<T>(a, s)))) }, a>(named, waits<T>(s));
    let kept = waits_is<T>(r.state, s, _);
    r
}
''' % (pre,G,G,pre,pre,lem,G,G)
s+=more("owner","Owns","","owner_waits").replace("fn owner_waits<T: ?Discard + ?Send, a: Loc, x: Parts>","fn owner_to_wait<T: ?Discard + ?Send, a: Loc, x: Parts>")
s+=more("wait","Waits","","wait_again").replace("fn wait_waits<","fn wait_more<")
s+='''
impl<T: ?Discard + ?Send> Arc<T> {
    pub fn get(&self) -> (e: &T) gives(@(snap!(e) === Self::value(snap!(self)))) {
        let at: @(self.ptr.loc() === self.a) = self.at;
        owner_get<T, { self.a }>(self.ptr, &self.cell)
    }
    // A handle that doesn't keep the value.
    pub fn downgrade(&self) -> (r: Weak<T>) needs(&Abort) {
        let at: @(self.ptr.loc() === self.a) = self.at;
        let cell = owner_to_wait<T, { self.a }, { Owns::stake(self.cell.state, self.a) }>(self.ptr, &self.cell);
        Weak { ptr: self.ptr, a: self.a, at: self.at, cell }
    }
}
impl<T: ?Discard + ?Send> Weak<T> {
    pub fn clone(&self) -> (r: Weak<T>) needs(&Abort) {
        let at: @(self.ptr.loc() === self.a) = self.at;
        let cell = wait_more<T, { self.a }, { Waits::stake(self.cell.state, self.a) }>(self.ptr, &self.cell);
        Weak { ptr: self.ptr, a: self.a, at: self.at, cell }
    }
}
'''
open('/tmp/arc2/fa.txt','w').write(s)
