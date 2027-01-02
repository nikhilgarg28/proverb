import re
f7=open('/tmp/arc2/f7.txt').read()
# room helpers from the wait ones
i=f7.index("fn wait_second<")
room=f7[i:].replace("Waits<T>","Room<T>").replace("Waits::","Room::").replace("fn wait_","fn room_")
s='''
// ---- A new block. ----

// A block that is big enough, with nothing in it.
#[derive(Phantom)]
struct Room<T: ?Discard + ?Send> { n: Nat, al: Nat }
impl<T: ?Discard + ?Send> State<Parts, Loc> for Room<T> {
    logic fn holds(self: Snap<Self>, a: Loc) -> Prop { a.addr().off === 0 && front<T>() + 1 <= self.n }
    logic fn stake(self: Snap<Self>, a: Loc) -> Parts { one(a.addr().blk, newborn(self.n, self.al)) }
}
logic fn by_one(n: Nat, k: Nat, e: @(k === 1)) -> @(n * k === n) { let c: @(n * k === n * 1) = congr(e, |z: Nat| n * z); let d: @(n * 1 === n) = _; trans(c, d) }
logic fn room<T: ?Discard + ?Send>(n: Nat, al: Nat) -> Snap<Room<T>> { Room { n, al } }
logic fn room_is<T: ?Discard + ?Send>(a: Loc, n: Nat, al: Nat, s: Snap<Room<T>>, e: @(s === room<T>(n, al))) -> @(Room::stake(s, a) === one(a.addr().blk, newborn(n, al))) { subst(sym(e), |z: Snap<Room<T>>| Room::stake(z, a) === one(a.addr().blk, newborn(n, al)), _) }
logic fn room_inside<T: ?Discard + ?Send>(a: Loc, s: Snap<Room<T>>, ok: @(Room::holds(s, a))) -> @(inside_block(a, front<T>(), Room::stake(s, a))) {
    let f: @(a.addr().off === 0 && front<T>() + 1 <= s.n) = ok;
    let u: @(layout_size<usize>() + layout_size<usize>() <= front<T>()) = two_fit<T>();
    let b: @(layout_size<u8>() === 1 && layout_size<()>() === 0) = _;
    let z: @(a.addr().off === 0) = _;
    let m1: @(second(a).addr().off === a.addr().off + 1 * layout_size<usize>()) = _;
    let m2: @(1 * layout_size<usize>() === layout_size<usize>()) = _;
    let o1: @(second(a).addr().off === layout_size<usize>()) = _;
    let m3: @(a.elem<u8>(front<T>()).addr().off === a.addr().off + front<T>() * layout_size<u8>()) = _;
    let b1: @(layout_size<u8>() === 1) = _;
    let m4: @(front<T>() * layout_size<u8>() === front<T>()) = by_one(front<T>(), layout_size<u8>(), b1);
    let o2: @(a.elem<u8>(front<T>()).addr().off === front<T>()) = _;
    let b2: @(layout_size<()>() === 0) = _;
    let m5: @(a.elem<u8>(front<T>()).elem<()>(1).addr().off === a.elem<u8>(front<T>()).addr().off + 1 * layout_size<()>()) = _;
    let o3: @(a.elem<u8>(front<T>()).elem<()>(1).addr().off === front<T>()) = _;
    let l1 = new_inside(s.n, s.al, a.addr().blk, second(a), layout_size<usize>(), _, _);
    let l2 = new_inside(s.n, s.al, a.addr().blk, a.elem<u8>(front<T>()), layout_size<u8>(), _, _);
    let l3 = new_inside(s.n, s.al, a.addr().blk, a.elem<u8>(front<T>()).elem<()>(1), layout_size<()>(), _, _);
    let all: @(unfold!(inside_block(a, front<T>(), one(a.addr().blk, newborn(s.n, s.al))))) = _;
    all
}
logic fn two_fit<T: ?Discard + ?Send>() -> @(layout_size<usize>() + layout_size<usize>() <= front<T>()) {
    let f = front_fits<T>();
    let c: @(counts_size() <= front<T>()) = _;
    subst(sym(counts_are()), |k: Nat| k <= front<T>(), c)
}

'''+room+'''
// A value without bytes gets one, so that a pointer to it stays inside the block.
fn body_of<T: ?Discard + ?Send>() -> (n: usize) gives(@(1 <= n), @(layout_size<T>() <= n)) {
    let n = size_of<T>();
    let e: @(n === layout_size<T>()) = _;
    if n == 0 { 1 } else { n }
}
fn block_align_of<T: ?Discard + ?Send>() -> (n: usize) gives(@(is_pow2(n)), @(layout_align<T>() <= n), @(layout_align<usize>() <= n)) {
    let a = align_of<T>();
    let b = align_of<usize>();
    let e: @(a === layout_align<T>()) = _;
    let f: @(b === layout_align<usize>()) = _;
    let p: @(is_pow2(a)) = subst(sym(e), |k: Nat| is_pow2(k), layout_align_is_pow2<T>());
    let q: @(is_pow2(b)) = subst(sym(f), |k: Nat| is_pow2(k), layout_align_is_pow2<usize>());
    if a <= b { b } else { a }
}

logic fn contents<T: ?Discard + ?Send>(value: Snap<T>, n: Nat, al: Nat, birth: Snap<Birth>) -> Snap<Contents<T>> { Contents { value, n, al, birth } }
logic fn contents_is<T: ?Discard + ?Send>(value: Snap<T>, n: Nat, al: Nat, birth: Snap<Birth>) -> @(contents<T>(value, n, al, birth).value === value && contents<T>(value, n, al, birth).birth === birth && contents<T>(value, n, al, birth).n === n && contents<T>(value, n, al, birth).al === al) { _ }
logic fn contents_value<T: ?Discard + ?Send>(value: Snap<T>, n: Nat, al: Nat, birth: Snap<Birth>) -> @(value === contents<T>(value, n, al, birth).value) { _ }
logic fn contents_birth<T: ?Discard + ?Send>(value: Snap<T>, n: Nat, al: Nat, birth: Snap<Birth>) -> @(birth === contents<T>(value, n, al, birth).birth) { _ }
logic fn all_fine<T: ?Discard + ?Send>(a: Loc, s: Snap<Contents<T>>, off: @(a.addr().off === 0), b1: @(s.birth.a === a), b2: @(s.birth.n === s.n), b3: @(s.birth.al === s.al), p: @(is_pow2(s.al)), q: @(layout_align<T>() <= s.al), r: @(layout_align<usize>() <= s.al), u: @(front<T>() + 1 <= s.n), v: @(front<T>() + layout_size<T>() <= s.n)) -> @(fine<T>(a, s)) {
    let k = plan<T>(a, s);
    let two = two_fit<T>();
    let w: @(k.held.width === layout_size<T>()) = record_width<T>(s.value, copyable<T>());
    let z = birth_size();
    let y0: @(k.mark.width === layout_size<Birth>()) = record_width<Birth>(s.birth, copyable<Birth>());
    let y: @(k.mark.width === 0) = _;
    let al1 = block_alignment<T>(s.al, p, q);
    let al2 = block_alignment<usize>(s.al, p, r);
    let m = front_aligned<T>();
    let h: @(k.off + k.held.width <= k.size) = _;
    let some: @(layout_size<usize>() !== 0) = _;
    let room: @(2 <= k.off) = { let j: @(2 <= front<T>()) = _; j };
    let c: @(sane(k)) = sane_of(k, _, _, _, _, h, y, _, al2);
    let all: @(unfold!(fine<T>(a, s))) = _;
    all
}

// The four writes that fill a new block.
logic fn new_steps<T: ?Discard + ?Send>(a: Loc, s: Snap<Contents<T>>, ok: @(fine<T>(a, s)))
    -> @(stores<Counted, T>(own(plan<T>(a, s), newborn(s.n, s.al)), a.elem<u8>(front<T>()), s.value, copyable<T>(), own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))))
        && stores<Counted, Birth>(own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))), a.elem<u8>(front<T>()).elem<()>(1), s.birth, copyable<Birth>(), own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))))
        && begins<Counted, usize>(own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))), second(a), Word::Bits(1), own(plan<T>(a, s), at_second(1, half(plan<T>(a, s)))), own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))))
        && begins<Counted, usize>(own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))), a, Word::Bits(1), own(plan<T>(a, s), at_first(1, lent(plan<T>(a, s)))), own(plan<T>(a, s), owner(lent(plan<T>(a, s)))))) {
    let f: @(unfold!(fine<T>(a, s))) = ok;
    let k = plan<T>(a, s);
    let z = birth_size();
    let w = birth_fits<T>(a, s, ok);
    let u = front_aligned<T>();
    let n: @(shown(1, Word::Bits(1))) = one_shown();
    let e1: @(stores<Counted, T>(own(k, newborn(s.n, s.al)), a.elem<u8>(front<T>()), s.value, copyable<T>(), own(k, sole(0, valued(k))))) = value_in<T>(k, s.value, copyable<T>(), _, _, _, _);
    let e2: @(stores<Counted, Birth>(own(k, sole(0, valued(k))), a.elem<u8>(front<T>()).elem<()>(1), s.birth, copyable<Birth>(), own(k, sole(0, tagged(k))))) = mark_in<Birth>(k, s.birth, copyable<Birth>(), _, _, _, _, _);
    let e3: @(begins<Counted, usize>(own(k, sole(0, tagged(k))), second(a), Word::Bits(1), own(k, at_second(1, half(k))), own(k, sole(0, half(k))))) = second_in(k, Word::Bits(1), n, _, _);
    let e4: @(begins<Counted, usize>(own(k, sole(0, half(k))), a, Word::Bits(1), own(k, at_first(1, lent(k))), own(k, owner(lent(k))))) = first_in(k, Word::Bits(1), n, _);
    _
}
logic fn one_shown() -> @(shown(1, Word::Bits(1))) {
    let h: @(1 < <usize as Counter>::modulus()) = _;
    let r = small_rem(1, h);
    let e: @(Word::Bits(1) === Word::Bits(1 % <usize as Counter>::modulus())) = congr(sym(r), |n: Nat| Word::Bits(n));
    e
}

// Writes the value, the right to the block, and both counts.
fn fill<T: ?Discard + ?Send, a: Loc>(p: Ptr<usize>, q: Ptr<usize>, v: Ptr<T>, t: Ptr<Birth>, value: T, birth: Birth, s: Snap<Contents<T>>, h: Holding<Parts, Counted, { own(plan<T>(a, s), newborn(s.n, s.al)) }>)
    -> (c: Claim<Counted, Loc, Owns<T>, a>)
    needs(ok: @(fine<T>(a, s)), v1: @(snap!(value) === s.value), b1: @(snap!(birth) === s.birth), at: @(p.loc() === a), at2: @(q.loc() === second(a)), at3: @(v.loc() === a.elem<u8>(front<T>())), at4: @(t.loc() === a.elem<u8>(front<T>()).elem<()>(1)))
    gives(@(c.state === owns<T>(s)))
{
    let all = new_steps<T>(a, s, ok);
    let e1 = moved_store<T>(own(plan<T>(a, s), newborn(s.n, s.al)), a.elem<u8>(front<T>()), v.loc(), s.value, snap!(value), own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))), at3, v1, _);
    let h1 = store_at<T, Parts, Counted, { own(plan<T>(a, s), newborn(s.n, s.al)) }, { own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))) }>(v, value, h);
    let e2 = moved_store<Birth>(own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))), a.elem<u8>(front<T>()).elem<()>(1), t.loc(), s.birth, snap!(birth), own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))), at4, b1, _);
    let h2 = store_at<Birth, Parts, Counted, { own(plan<T>(a, s), sole(0, valued(plan<T>(a, s)))) }, { own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))) }>(t, birth, h1);
    let e3 = moved_begin(own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))), second(a), q.loc(), own(plan<T>(a, s), at_second(1, half(plan<T>(a, s)))), own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))), at2, _);
    let h3 = begin<usize, Parts, Counted, { own(plan<T>(a, s), sole(0, tagged(plan<T>(a, s)))) }, { own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))) }>(q, 1, own(plan<T>(a, s), at_second(1, half(plan<T>(a, s)))), h2);
    let e4 = moved_begin(own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))), a, p.loc(), own(plan<T>(a, s), at_first(1, lent(plan<T>(a, s)))), own(plan<T>(a, s), owner(lent(plan<T>(a, s)))), at, _);
    let h4 = begin<usize, Parts, Counted, { own(plan<T>(a, s), sole(0, half(plan<T>(a, s)))) }, { own(plan<T>(a, s), owner(lent(plan<T>(a, s)))) }>(p, 1, own(plan<T>(a, s), at_first(1, lent(plan<T>(a, s)))), h3);
    claim_of<Parts, Counted, Loc, Owns<T>, { own(plan<T>(a, s), owner(lent(plan<T>(a, s)))) }, a>(h4, owns<T>(s))
}
logic fn moved_store<T: ?Discard + ?Send>(x: Parts, l: Loc, l2: Loc, w: Snap<T>, w2: Snap<T>, y: Parts, e: @(l2 === l), f: @(w2 === w), h: @(stores<Counted, T>(x, l, w, copyable<T>(), y))) -> @(stores<Counted, T>(x, l2, w2, copyable<T>(), y)) {
    let a = subst(sym(e), |z: Loc| stores<Counted, T>(x, z, w, copyable<T>(), y), h);
    subst(sym(f), |z: Snap<T>| stores<Counted, T>(x, l2, z, copyable<T>(), y), a)
}
logic fn moved_begin(x: Parts, l: Loc, l2: Loc, d: Parts, y: Parts, e: @(l2 === l), h: @(begins<Counted, usize>(x, l, Word::Bits(1), d, y))) -> @(begins<Counted, usize>(x, l2, <usize as Atom>::word(snap!(1usize)), d, y)) {
    let w: @(<usize as Atom>::word(snap!(1usize)) === Word::Bits(1)) = _;
    let a = subst(sym(e), |z: Loc| begins<Counted, usize>(x, z, Word::Bits(1), d, y), h);
    subst(sym(w), |z: Word| begins<Counted, usize>(x, l2, z, d, y), a)
}

impl<T: ?Discard + ?Send> Arc<T> {
    // Moves `value` into a block of its own. Without memory for one it
    // gives the value back.
    pub fn new(value: T) -> (r: Result<Arc<T>, T>) needs(&Heap, m: &mut Malloc) {
        let id = Malloc::id_is();
        let start = front_of<T>();
        let two = two_fit<T>();
        let body = body_of<T>();
        let align = block_align_of<T>();
        if body > usize::MAX - start {
            return Result::Err(value);
        }
        {
            {
                let size = start + body;
                let some: @(size > 0) = _;
                match m.alloc(size, align) {
                    Option::None => Result::Err(value),
                    Option::Some((a, n, raw, _h)) => {
                        let al: Nat = std::heap::Bytes::block_align(snap!(raw.bytes));
                        let least = std::heap::Bytes::block_align_least(snap!(raw.bytes));
                        let enough: @(align <= al) = _;
                        let (b, f) = raw.release<al, SYS>();
                        let (born, h, zero) = adopt<Parts, Counted>(a, n, al, SYS, one(a.addr().blk, newborn(n, al)), f);
                        let p: Ptr<usize> = b.cast();
                        let at: @(p.loc() === a) = _;
                        let fits: @(front<T>() + 1 <= n) = _;
                        let hold: @(Room::holds(room<T>(n, al), a)) = { let q: @(a.addr().off === 0 && front<T>() + 1 <= n) = _; q };
                        let c = claim_of<Parts, Counted, Loc, Room<T>, { one(a.addr().blk, newborn(n, al)) }, a>(h, room<T>(n, al));
                        let good = valid(&c);
                        let inside = room_inside<T>(a, c.state, good);
                        let q = room_second<T, a>(p, &c);
                        let v = room_value<T, a>(p, &c);
                        let t = room_birth<T, a>(v, &c);
                        let was = room_is<T>(a, n, al, c.state, _);
                        let h = holding<Parts, Counted, Loc, Room<T>, { one(a.addr().blk, newborn(n, al)) }, a>(c);
                        let birth = Birth { a, n, al, born };
                        let s: Snap<Contents<T>> = contents<T>(snap!(value), n, al, snap!(birth));
                        let a0: @(birth.a === a) = _;
                        let n0: @(birth.n === n) = _;
                        let l0: @(birth.al === al) = _;
                        let is = contents_is<T>(snap!(value), n, al, snap!(birth));
                        let b1: @(s.birth.a === a) = a0;
                        let b2: @(s.birth.n === s.n) = n0;
                        let b3: @(s.birth.al === s.al) = l0;
                        let q1: @(layout_align<T>() <= al) = _;
                        let q2: @(layout_align<usize>() <= al) = _;
                        let r1: @(front<T>() + layout_size<T>() <= n) = _;
                        let pw: @(is_pow2(al)) = _;
                        let ok = all_fine<T>(a, s, _, b1, b2, b3, pw, q1, q2, fits, r1);
                        let v1: @(snap!(value) === s.value) = contents_value<T>(snap!(value), n, al, snap!(birth));
                        let w1: @(snap!(birth) === s.birth) = contents_birth<T>(snap!(value), n, al, snap!(birth));
                        let cell = fill<T, a>(p, q, v, t, value, birth, s, h);
                        Result::Ok(Arc { ptr: p, a, at, cell })
                    }
                }
            }
        }
    }
}
'''
open('/tmp/arc2/f9.txt','w').write(s)
