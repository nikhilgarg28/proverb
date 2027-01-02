s=open('/tmp/arc2/at0.txt').read()
s=s.replace("begin, finish,","begin, compare_exchange, fetch_add, fetch_and, fetch_max, fetch_min, fetch_or, fetch_sub, fetch_xor, finish, load, store, swap,")
s=s.replace("StepOrder, StoreOrder, acquired","StepOrder, StoreOrder, Taken, acquired")
s+='''
fn no_deposit<K2: StepOrder, x: HeapStake>(t: Taken<HeapStake, Heap, K2, x>) needs(e: @(x === none())) {
    end_claim(acquired(t))
}

// What the claim to such a cell says: nothing about the number in it.
#[derive(Phantom)]
struct Shared<T: Typed> {}
impl<T: Typed> State<HeapStake, Loc> for Shared<T> {
    logic fn holds(self: Snap<Self>, a: Loc) -> Prop { a === a }
    logic fn stake(self: Snap<Self>, a: Loc) -> HeapStake { shared_cell<T>(a) }
}
logic fn shared<T: Typed>() -> Snap<Shared<T>> { Shared {} }
logic fn shared_ok<T: Typed>(s: Snap<Shared<T>>, a: Loc) -> @(Shared::holds(s, a) && shared_cell<T>(a) === Shared::stake(s, a) && Shared::stake(s, a) === shared_cell<T>(a)) { _ }

logic fn same_loc(x: Loc, y: Loc, z: Loc, e: @(x === y), h: @(y === z)) -> @(x === z) { trans(e, h) }

// Linear until `Drop` may take `needs` (RFC 0049).
#[derive(!Discard)]
pub struct Atomic<T: Atom + Copy + Typed> {
    ptr: Ptr<T>,
    a: Loc,
    at: @(ptr.loc() === a),
    cell: Claim<Heap, Loc, Shared<T>, a>,
    n: Nat,
    sized: @(n === layout_size<T>()),
    rest: Spent<a, n>,
    carved: @(rest.size() === layout_size<T>() && rest.count() === 1),
    ticket: Receipt<a, n>,
    from: @((n > 0 ==> ticket.issuer() === Malloc::id()) && ticket.align() === rest.block_align()),
}

fn start<T: Atom + Copy + Typed, a: Loc>(p: Ptr<T>, g: Grant<T, a, FULL>, v: T) -> (c: Claim<Heap, Loc, Shared<T>, a>)
    needs(at: @(p.loc() === a), free: @(g.slot() === Slot::Uninit))
{
    let same: @(g.slot() === emptied<T>()) = trans(free, sym(emptied_is<T>()));
    let h = g.into_holding(emptied<T>());
    let b: @(atomic::begins<Heap, T>(cell_of<T>(a, emptied<T>()), p.loc(), T::word(snap!(v)), none(), shared_cell<T>(a))) =
        subst(sym(at), |z: Loc| atomic::begins<Heap, T>(cell_of<T>(a, emptied<T>()), z, T::word(snap!(v)), none(), shared_cell<T>(a)), shared_begins<T>(a, T::word(snap!(v))));
    let h = begin<T, HeapStake, Heap, { cell_of<T>(a, emptied<T>()) }, { shared_cell<T>(a) }>(p, v, none(), h);
    let ok = shared_ok<T>(shared<T>(), a);
    corp::claim<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(h, shared<T>())
}

fn stop<T: Atom + Copy + Typed, a: Loc>(p: Ptr<T>, c: Claim<Heap, Loc, Shared<T>, a>) -> (v: T, g: Grant<T, a, FULL>)
    needs(at: @(p.loc() === a))
    gives(@(g.slot() === Slot::Uninit))
{
    let ok = shared_ok<T>(c.state, a);
    let h = corp::holding<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(c);
    let b = subst(sym(at), |z: Loc| atomic::ends<Heap, T>(shared_cell<T>(a), z, |_w: Word| |_d: HeapStake| cell_of<T>(a, emptied<T>())), shared_ends<T>(a));
    let (d, y, v, h) # (came, seen) = finish<T, HeapStake, Heap, { shared_cell<T>(a) }>(p, h, |_w: Word| |_d: HeapStake| cell_of<T>(a, emptied<T>()));
    let e: @(y === cell_of<T>(a, emptied<T>())) = came;
    let h = Holding::exchange(h, cell_of<T>(a, emptied<T>()), exchanges_equal<Heap>(y, cell_of<T>(a, emptied<T>()), e));
    let g = Grant::from_holding(emptied<T>(), h);
    let r: @(g.slot() === Slot::Uninit) = trans(_, emptied_is<T>());
    (v, g)
}

impl<T: Atom + Copy + Typed> Atomic<T> {
    pub fn new(v: T) -> (r: Result<Atomic<T>, T>) needs(&Heap, m: &mut Malloc) {
        let size = size_of<T>();
        let align = align_of<T>();
        let e: @(align === layout_align<T>()) = _;
        let pow2: @(is_pow2(align)) = subst(sym(e), |k: Nat| is_pow2(k), layout_align_is_pow2<T>());
        if size == 0 {
            let (a, p, b, ticket) = std::heap::nothing(align);
            let raw: Raw<a, 0> = Raw { ptr: p, at: _, bytes: b, ticket, paired: _ };
            Result::Ok(Atomic::made(v, a, 0, raw))
        } else {
            match m.alloc(size, align) {
                Option::Some((a, n, block, _h)) => Result::Ok(Atomic::made(v, a, n, block)),
                Option::None => Result::Err(v),
            }
        }
    }
    fn made(v: T, a: Loc, n: Nat, block: Raw<a, n>) -> Atomic<T>
        needs(@(n === layout_size<T>()), @(layout_align<T>() <= block.bytes.align()), @(n > 0 ==> block.ticket.issuer() === Malloc::id()))
    {
        let Raw { ptr: raw, at: raw_at, bytes, ticket, paired } = block;
        let (grant, rest) = bytes.into_grant<T>();
        let ptr: Ptr<T> = raw.cast();
        let at = same_loc(ptr.loc(), raw.loc(), a, _, raw_at);
        let cell = start<T, a>(ptr, grant, v);
        Atomic { ptr, a, at, cell, n, sized: _, rest, carved: _, ticket, from: _ }
    }

    // The last number, when nobody else uses the place any more.
    pub fn into_inner(self) -> T needs(&Heap, m: &mut Malloc) {
        let Atomic { ptr, a, at, cell, n: _n, sized, rest, carved, ticket, from } = self;
        let (v, grant) = stop<T, a>(ptr, cell);
        let bytes = Bytes::from_grant(grant, rest);
        if size_of<T>() == 0 {
            std::heap::forget_nothing(bytes, ticket);
        } else {
            let raw: Ptr<u8> = ptr.cast();
            let raw_at = same_loc(raw.loc(), ptr.loc(), a, _, at);
            m.free(Raw { ptr: raw, at: raw_at, bytes, ticket, paired: _ });
        }
        v
    }

    pub fn load<O: LoadOrder>(&self, order: O) -> T {
        load_at<T, O, { self.a }>(self.ptr, order, &self.cell) # (self.at)
    }
    pub fn store<O: StoreOrder>(&self, v: T, order: O) {
        store_at<T, O, { self.a }>(self.ptr, v, order, &self.cell) # (self.at)
    }
    // Writes `v` and gives the number that was there.
    pub fn swap<O: StepOrder>(&self, v: T, order: O) -> T {
        swap_at<T, O, { self.a }>(self.ptr, v, order, &self.cell) # (self.at)
    }
    // Writes `v` if `expected` is there. Otherwise gives what is there.
    pub fn compare_exchange<O: StepOrder, F: LoadOrder>(&self, expected: T, v: T, order: O, failed: F) -> (r: Result<T, T>)
        gives(@(match snap!(r) { Result::Ok(x) => x === snap!(expected), Result::Err(x) => T::word(x) !== T::word(snap!(expected)) }))
    {
        exchange_at<T, O, F, { self.a }>(self.ptr, expected, v, order, failed, &self.cell) # (self.at)
    }
}

fn load_at<T: Atom + Copy + Typed, O: LoadOrder, a: Loc>(p: Ptr<T>, order: O, c: &Claim<Heap, Loc, Shared<T>, a>) -> T needs(at: @(p.loc() === a)) {
    let ok = shared_ok<T>(c.state, a);
    let here = steps_there<T>(a, p.loc(), shared_cell<T>(a), at, _);
    let q: @(forall |u: Snap<T>| loads<Heap>(p.loc(), shared_cell<T>(a), idle(), T::word(u))) = |u: Snap<T>| quiet_load(p.loc(), shared_cell<T>(a), T::word(u));
    let (x, d, v, more) # (came, seen) = load(p, order, &holding_of<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(&c), idle());
    let e: @(x === none()) = came;
    end_claim(acquired(more));
    v
}
fn store_at<T: Atom + Copy + Typed, O: StoreOrder, a: Loc>(p: Ptr<T>, v: T, order: O, c: &Claim<Heap, Loc, Shared<T>, a>) needs(at: @(p.loc() === a)) {
    let ok = shared_ok<T>(c.state, a);
    let here = steps_there<T>(a, p.loc(), shared_cell<T>(a), at, _);
    let q = quiet_store(p.loc(), T::word(snap!(v)));
    let hand = nothing_held();
    let got = store(p, v, order, &holding_of<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(&c), hand, none(), none());
    end_claim(got)
}
fn swap_at<T: Atom + Copy + Typed, O: StepOrder, a: Loc>(p: Ptr<T>, v: T, order: O, c: &Claim<Heap, Loc, Shared<T>, a>) -> T needs(at: @(p.loc() === a)) {
    let ok = shared_ok<T>(c.state, a);
    let here = steps_there<T>(a, p.loc(), shared_cell<T>(a), at, _);
    let q: @(forall |u: Snap<T>| step_from<Heap>(p.loc(), shared_cell<T>(a), none(), none(), idle(), idle(), idle(), T::word(u), T::word(snap!(v)))) =
        |u: Snap<T>| quiet_from(p.loc(), shared_cell<T>(a), T::word(u), T::word(snap!(v)));
    let hand = nothing_held();
    let (l, d, old, got, more) # (came, seen) = swap(p, v, order, &holding_of<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(&c), hand, none(), idle(), idle(), idle());
    let e: @(l === none()) = came;
    end_claim(got);
    end_claim(acquired(more));
    old
}
logic fn none_if(b: bool, l: HeapStake, x: HeapStake, no: @(x === none()), y: @(b ==> l === none()), n: @(!b ==> l === x)) -> @(l === none()) {
    if h: b { _ } else { let e: @(l === x) = _; trans(e, no) }
}
logic fn none_then(b: bool, l: HeapStake, x: HeapStake, no: @(x === none()), y: @(b ==> l === x), n: @(!b ==> l === none())) -> @(l === none()) {
    if h: b { let e: @(l === x) = _; trans(e, no) } else { _ }
}
logic fn idle_is(w: Word, d: HeapStake) -> @(idle()(w)(d) === none()) { _ }
fn exchange_at<T: Atom + Copy + Typed, O: StepOrder, F: LoadOrder, a: Loc>(p: Ptr<T>, expected: T, v: T, order: O, failed: F, c: &Claim<Heap, Loc, Shared<T>, a>) -> (r: Result<T, T>)
    needs(at: @(p.loc() === a))
    gives(@(match snap!(r) { Result::Ok(x) => x === snap!(expected), Result::Err(x) => T::word(x) !== T::word(snap!(expected)) }))
{
    let ok = shared_ok<T>(c.state, a);
    let here = steps_there<T>(a, p.loc(), shared_cell<T>(a), at, _);
    let q = quiet_from(p.loc(), shared_cell<T>(a), T::word(snap!(expected)), T::word(snap!(v)));
    let not: @(forall |u: Snap<T>| loads<Heap>(p.loc(), plus(shared_cell<T>(a), none()), idle(), T::word(u))) = |u: Snap<T>| quiet_load(p.loc(), plus(shared_cell<T>(a), none()), T::word(u));
    let hand = nothing_held();
    let (g, l, k, d, done, old, got, more, copy) # (_seen, same, other) =
        compare_exchange(p, expected, v, order, failed, &holding_of<HeapStake, Heap, Loc, Shared<T>, { shared_cell<T>(a) }, a>(&c), hand, none(), idle(), idle(), idle(), idle());
    let i = idle_is(T::word(snap!(old)), d);
    let kn: @(k === none()) = none_if(snap!(done), k, idle()(T::word(snap!(old)))(d), i, _, _);
    let gn: @(g === none()) = none_if(snap!(done), g, none(), _, _, _);
    let ln: @(l === none()) = none_then(snap!(done), l, idle()(T::word(snap!(old)))(d), i, _, _);
    end_claim(got);
    end_claim(acquired(more));
    end_claim(acquired(copy));
    if done { Result::Ok(expected) } else { Result::Err(old) }
}
'''
ops=[('add','Adds `n`, wrapping around at the end of the type,'),('sub','Subtracts `n`, wrapping around at the end of the type,'),('and','Keeps the bits that `n` has too'),('or','Sets the bits of `n`'),('xor','Flips the bits of `n`'),('min','Leaves the smaller of the two'),('max','Leaves the larger of the two')]
nx={'add':'(v + T::number(snap!(n))) % T::modulus()','sub':'atomic::back(v, T::number(snap!(n)), T::modulus())','and':'bit_and(v, T::number(snap!(n)))','or':'bit_or(v, T::number(snap!(n)))','xor':'bit_xor(v, T::number(snap!(n)))','min':'atomic::lesser<T>(v, T::number(snap!(n)))','max':'atomic::greater<T>(v, T::number(snap!(n)))'}
s=s.replace("{Nat, Snap, congr,","{Nat, Snap, bit_and, bit_or, bit_xor, congr,")
s+="\nimpl<T: Atom + Counter + Copy + Typed> Atomic<T> {\n"
for o,d in ops:
    s+=f'''    // {d} and gives the number that was there.
    pub fn fetch_{o}<O: StepOrder>(&self, n: T, order: O) -> T {{
        {o}_at<T, O, {{ self.a }}>(self.ptr, n, order, &self.cell) # (self.at)
    }}
'''
s+="}\n"
for o,_ in ops:
    s+=f'''fn {o}_at<T: Atom + Counter + Copy + Typed, O: StepOrder, a: Loc>(p: Ptr<T>, n: T, order: O, c: &Claim<Heap, Loc, Shared<T>, a>) -> T needs(at: @(p.loc() === a)) {{
    let ok = shared_ok<T>(c.state, a);
    let here = steps_there<T>(a, p.loc(), shared_cell<T>(a), at, _);
    let q = quiet_steps(p.loc(), shared_cell<T>(a), |v: Nat| {nx[o]});
    let hand = nothing_held();
    let (l, d, old, got, more) # (came, seen) = fetch_{o}(p, n, order, &holding_of<HeapStake, Heap, Loc, Shared<T>, {{ shared_cell<T>(a) }}, a>(&c), hand, none(), idle_n(), idle_n(), idle_n());
    let e: @(l === none()) = came;
    end_claim(got);
    end_claim(acquired(more));
    old
}}
'''
open('/tmp/arc2/std/atomics.prvb','w').write(s)
