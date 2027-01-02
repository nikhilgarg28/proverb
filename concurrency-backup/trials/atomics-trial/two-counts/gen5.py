P=lambda **k: "part(%s, %s, %s, %s, %s, %s)"%(k.get('o','Lying::None'),k.get('c','Many::None'),k.get('d','Many::None'),k.get('t','0'),k.get('s','Lying::None'),k.get('w','Lying::None'))
M="<usize as Counter>::modulus()"
B="l.addr().blk"
def width(f): return "at_width(|m: Nat| %s, "%f("m")+", ".join("{ let r: @(%s) = _; r }"%f(w) for w in ("65536","4294967296","18446744073709551616"))+")"
out="""
// ---- The number that a count shows. ----

pub logic fn up(v: Nat) -> Nat { (v + 1) %% %(M)s }
pub logic fn down(v: Nat) -> Nat { back(v, 1, %(M)s) }
pub logic fn bits_same(a: Nat, b: Nat, e: @(Word::Bits(a) === Word::Bits(b))) -> @(a === b) { _ }
// What holds for each width that a machine may have holds for this one's.
pub logic fn at_width(p: Nat -> Prop, a: @(p(65536)), b: @(p(4294967296)), c: @(p(18446744073709551616))) -> @(p(%(M)s)) {
    let e: @(%(M)s === 65536 || (%(M)s === 4294967296 || %(M)s === 18446744073709551616)) = _;
    match e {
        Or::Left @ h => subst(sym(h), p, a),
        Or::Right @ o => match o { Or::Left @ h => subst(sym(h), p, b), Or::Right @ h => subst(sym(h), p, c) },
    }
}
"""%dict(M=M)
imp=lambda *a: " ==> ".join(a)
def lem(name,params,concl,hyps,args):
    """hyps(m), concl(m)"""
    f=lambda m: imp(*[h(m) for h in hyps],concl(m))
    s=f"logic fn {name}({params}) -> @({concl(M)}) {{\n    let f0: @({f(M)}) = {width(f)};\n"
    for i,a in enumerate(args): s+=f"    let f{i+1}: @({imp(*[h(M) for h in hyps[i+1:]],concl(M))}) = f{i}({a});\n"
    return s+f"    f{len(args)}\n}}\n"
out+="pub "+lem("small_rem",f"n: Nat, h: @(n < {M})",lambda m:f"n % {m} === n",[lambda m:f"n < {m}"],["h"])
out+=lem("wrap_up","n: Nat",lambda m:f"(n % {m} + 1) % {m} === (n + 1) % {m}",[],[])
out+=lem("less_mod",f"n: Nat, v: Nat, r: Nat, h: @(v === (n + 1) % {M}), c: @(1 <= v), d: @(r + 1 === v)",lambda m:f"r === n % {m}",[lambda m:f"v === (n + 1) % {m}",lambda m:"1 <= v",lambda m:"r + 1 === v"],["h","c","d"])
out+=lem("less_round",f"n: Nat, r: Nat, h: @(0 === (n + 1) % {M}), d: @(r + 1 === {M})",lambda m:f"r === n % {m}",[lambda m:f"0 === (n + 1) % {m}",lambda m:f"r + 1 === {m}"],["h","d"])
out+=lem("some_width","",lambda m:f"1 <= {m}",[],[])
out+=lem("zero_shown","",lambda m:f"0 % {m} === 0",[],[])
out+=f"""pub logic fn next_shown(n: Nat, v: Nat, h: @(shown(n, Word::Bits(v)))) -> @(shown(n + 1, Word::Bits(up(v)))) {{
    let e: @(Word::Bits(v) === Word::Bits(n % {M})) = h;
    let f: @(v === n % {M}) = bits_same(v, n % {M}, e);
    let g: @(up(v) === (n + 1) % {M}) = trans(congr(f, |k: Nat| (k + 1) % {M}), wrap_up(n));
    congr(g, |k: Nat| Word::Bits(k))
}}
pub logic fn less_shown(n: Nat, v: Nat, h: @(shown(n + 1, Word::Bits(v)))) -> @(shown(n, Word::Bits(down(v)))) {{
    let e: @(Word::Bits(v) === Word::Bits((n + 1) % {M})) = h;
    let f: @(v === (n + 1) % {M}) = bits_same(v, (n + 1) % {M}, e);
    let g: @(down(v) === n % {M}) = if c: decide!(1 <= v) {{
        let d: @(down(v) + 1 === v) = back_from(v, 1, {M}, c);
        less_mod(n, v, down(v), f, c, d)
    }} else {{
        let z: @(v === 0) = _;
        let s: @(v < 1) = _;
        let a: @(1 <= {M}) = some_width();
        let d: @(down(v) + 1 === v + {M}) = back_round(v, 1, {M}, s, _);
        less_round(n, down(v), trans(sym(z), f), _)
    }};
    congr(g, |k: Nat| Word::Bits(k))
}}
pub logic fn not_zero(n: Nat, v: Nat, h: @(shown(n, Word::Bits(v))), some: @(v !== 0)) -> @(n >= 1) {{
    if c: decide!(n === 0) {{
        let e: @(Word::Bits(v) === Word::Bits(n % {M})) = h;
        let f: @(v === n % {M}) = bits_same(v, n % {M}, e);
        let nz: @(n === 0) = _;
        let z = trans(f, trans(congr(nz, |k: Nat| k % {M}), zero_shown()));
        unreachable(_)
    }} else {{ _ }}
}}
logic fn pred_again(n: Nat, h: @(n >= 1)) -> @(pred(n) + 1 === n) {{
    let j: Nat = to_nat(n - 1);
    let e: @(j + 1 === n) = _;
    subst(e, |k: Nat| pred(k) + 1 === k, congr(pred_succ(j), |k: Nat| k + 1))
}}
logic fn one_below(n: Nat, h: @(n >= 2)) -> @(pred(n) === pred(pred(n)) + 1) {{ let a = pred_again(n, _); let b = pred_again(pred(n), _); _ }}
logic fn two_below(n: Nat, h: @(n >= 2)) -> @(n === pred(pred(n)) + 2) {{ let a = pred_again(n, _); let b = pred_again(pred(n), _); _ }}

// ---- What a step leaves of a count, and what it gets. ----

pub logic fn owner(j: Info) -> Part {{ {P(c="Many::Some(0, j)")} }}
pub logic fn weak(j: Info) -> Part {{ {P(d="Many::Some(0, j)")} }}
pub logic fn unnamed() -> Part {{ {P(t="1")} }}

pub logic fn plus(y: Lying) -> Lying {{ match y {{ Lying::Count(n, i) => Lying::Count(n + 1, i), _ => y }} }}
pub logic fn minus(y: Lying) -> Lying {{ match y {{ Lying::Count(n, i) => Lying::Count(pred(n), i), _ => y }} }}
pub logic fn grown(p: Part) -> Part {{ {P(s="plus(p.strong)",w="plus(p.weak)")} }}
pub logic fn shrunk(p: Part) -> Part {{ {P(s="minus(p.strong)",w="minus(p.weak)")} }}
// `to`, if that was the last one.
pub logic fn ended(y: Lying, to: Part) -> Part {{ match y {{ Lying::Count(n, _i) => if decide!(n === 1) {{ to }} else {{ blank() }}, _ => blank() }} }}
pub logic fn ended_one(n: Nat, i: Info, to: Part, e: @(n === 1)) -> @(ended(Lying::Count(n, i), to) === to) {{ let d: @(decide!(n === 1) === true) = _; prove!(_) by |g: Goal| g.simplify(names!(ended)).check() }}
pub logic fn ended_more(n: Nat, i: Info, to: Part, e: @(n !== 1)) -> @(ended(Lying::Count(n, i), to) === blank()) {{ let d: @(decide!(n === 1) === false) = _; prove!(_) by |g: Goal| g.simplify(names!(ended)).check() }}
pub logic fn owner_in(y: Lying) -> Part {{ match y {{ Lying::Count(_n, i) => owner(i), _ => blank() }} }}

pub logic fn end_first(p: Part, to: Part) -> Part {{ ended(p.strong, to) }}
pub logic fn end_second(p: Part, to: Part) -> Part {{ ended(p.weak, to) }}
pub logic fn own_first(p: Part) -> Part {{ owner_in(p.strong) }}

pub logic fn more(b: Nat, d: Parts) -> Parts {{ one(b, grown((d.at)(b))) }}
pub logic fn fewer(b: Nat, d: Parts) -> Parts {{ one(b, shrunk((d.at)(b))) }}
pub logic fn last_first(b: Nat, d: Parts, to: Part) -> Parts {{ one(b, end_first((d.at)(b), to)) }}
pub logic fn last_second(b: Nat, d: Parts, to: Part) -> Parts {{ one(b, end_second((d.at)(b), to)) }}
pub logic fn owner_of(b: Nat, d: Parts) -> Parts {{ one(b, own_first((d.at)(b))) }}

pub logic fn blank_with(x: Part) -> @(mix(blank(), x) === x) {{ trans(mix_comm(blank(), x), mix_blank(x)) }}
"""
def some(p,wit): return "{ let no: @(%s) = _; let q: @(!((%s).only === Lying::None && (%s).owners === Many::None && (%s).strong === Lying::None && (%s).weak === Lying::None)) = _; q }"%(wit,p,p,p,p)
def seen(X,D,goal,call,wit,pre):
    """what the state lemma says, from the books in k2 : all_keep(mem, merge(one(b, mix(X,D)), rest))"""
    return f"""    let here = at_block(mem, {B}, mix({X}, {D}), rest, k2);
    let some = {some(f'mix({X}, {D})',wit)};
    let sees: @({goal}) = counts((mem.blocks)({B}), inside(mem.recs, {B}), mix({X}, {D}), (rest.at)({B}), {goal}, not_blank(mix({X}, {D}), some, (rest.at)({B})),
        |z: Block| |i0: Info| |p: Option<Nat>| |n0: Nat| |m0: Nat| |s: @(state(z, inside(mem.recs, {B}), mix(mix({X}, {D}), (rest.at)({B})), i0, p, n0, m0))| {call.replace('ST',f'z, inside(mem.recs, {B}), (rest.at)({B}), i0, p, n0, m0, s')}, here);
"""
def op(name,doc,kind,X,place,first,END=None,F=None):
    """first: deposit lies at the first count"""
    global out
    b=B
    D=lambda n="n",i="i": f"at_first({n}, {i})" if first else f"at_second({n}, {i})"
    O=lambda n="n",i="i": f"at_second({n}, {i})" if first else f"at_first({n}, {i})"
    isowner=X=="owner(j)"
    if kind=="grow":
        G=lambda d: f"step<Counted>(l, one({b}, {X}), none(), {d}, one({b}, {F}), none(), more({b}, {d}), Word::Bits(up(v)), more({b}, {d}))"
        joined=lambda d: f"merge(merge(one({b}, {X}), none()), {d})"
        jn=f"trans(congr(merge_none(one({b}, {X})), |q: Parts| merge(q, one({b}, DD))), at_one({b}, {X}, DD))"
    elif kind=="shrink":
        end="last_first" if first else "last_second"
        G=lambda d: f"step<Counted>(l, none(), one({b}, {X}), {d}, none(), {end}({b}, {d}, {END}), fewer({b}, {d}), Word::Bits(down(v)), none())"
        joined=lambda d: f"merge(merge(none(), one({b}, {X})), {d})"
        jn=f"trans(congr(none_with(one({b}, {X})), |q: Parts| merge(q, one({b}, DD))), at_one({b}, {X}, DD))"
    else:
        G=lambda d: f"step<Counted>(l, one({b}, {X}), one({b}, blank()), {d}, none(), owner_of({b}, {d}), more({b}, {d}), Word::Bits(up(v)), none())"
        joined=lambda d: f"merge(merge(one({b}, {X}), one({b}, blank())), {d})"
        jn=f"trans(congr(trans(at_one({b}, {X}, blank()), congr(mix_blank({X}), |q: Part| one({b}, q))), |q: Parts| merge(q, one({b}, DD))), at_one({b}, {X}, DD))"
    base=f"l: Loc, j: Info, v: Nat, d: Parts, mem: View, rest: Parts, is: @(l === {place})"+(", some_v: @(v !== 0)" if kind=="up" else "")
    basea="l, j, v, d, mem, rest, is"+(", some_v" if kind=="up" else "")
    kp=f"k: @(all_keep(mem, merge({joined('d')}, rest)))"
    def head(DD):
        return f"""    let e: @(d === one({b}, {DD})) = _;
    let k1 = subst(e, |z: Parts| all_keep(mem, merge({joined('z')}, rest)), k);
    let jn = {jn.replace('DD',DD)};
    let k2 = subst(jn, |z: Parts| all_keep(mem, merge(z, rest)), k1);
"""
    w="Word::Bits(v)"
    lf=("lies_first" if first else "lies_second"); lo=("lies_second" if first else "lies_first")
    at=lambda f: "first_of(i) === l" if f else "second(first_of(i)) === l"
    wit="Many::Some(0, j) !== Many::None" if isowner else "Lying::Count(n, i) !== Lying::None"
    # what the state lemmas say
    if isowner: know={True:("n >= 1 && i === j","owner_state(j, n, i, ST)"),False:("n >= 1 && i.strong === j.strong","owner_weak_state(j, n, i, ST)")}
    else: know={True:("i.strong === j.strong","weak_first_state(j, n, i, ST)"),False:("n >= 1 && i.strong === j.strong","weak_state(j, n, i, ST)")}
    # the other count
    out+=f"""
// {doc}
logic fn {name}_other({base}, n: Nat, i: Info, a: @({lo}(l, {w}, d, n, i)), {kp}) -> @({G('d')}) {{
    let all: @(d === one({b}, {O()}) && {at(not first)} && shown(n, {w})) = a;
{head(O())}{seen(X,O(),*know[not first],wit,None)}"""+("    let same: @(i === j) = _;\n    let si: @(i.strong === j.strong) = congr(same, |z: Info| z.strong);\n" if isowner and not first else "    let si: @(i.strong === j.strong) = _;\n")+""
    # contradiction: first op: l === j.strong, second(i.strong)===l ; second op: l === second(j.strong), i.strong === l
    if first: out+=f"    let ap = apart(j.strong);\n    let x: @(second(i.strong) === l) = _;\n    let y: @(second(j.strong) === j.strong) = trans(congr(sym(si), |z: Loc| second(z)), trans(x, is));\n    unreachable(_)\n}}\n"
    else: out+=f"    let ap = apart(j.strong);\n    let x: @(i.strong === l) = _;\n    let y: @(second(j.strong) === j.strong) = trans(sym(is), trans(sym(x), si));\n    unreachable(_)\n}}\n"
    # the right count
    fl="first_lies" if first else "second_lies"
    nocl=lambda n,i: f"{{ let q: @(!claims({D(n,i)})) = bare_count({n}, {i}, {'true' if first else 'false'}); q }}"
    nocl=lambda n,i: ("first_bare" if first else "second_bare")+f"({n}, {i})"
    out+=f"logic fn {name}_here({base}, n: Nat, i: Info, a: @({lf}(l, {w}, d, n, i)), {kp}) -> @({G('d')}) {{\n    let all: @(d === one({b}, {D()}) && {at(first)} && shown(n, {w})) = a;\n    let sh: @(shown(n, {w})) = _;\n    let at: @({at(first)}) = _;\n{head(D())}"
    if kind!="up": out+=seen(X,D(),*know[first],wit,None)
    if kind=="grow":
        if isowner and first:
            out+="    let ij: @(i === j) = _;\n    let mv = subst(sym(ij), |z: Info| moves(at_first(n, z), mix(owner(j), at_first(n + 1, z))), std::claims::clone(j, n, _));\n"
        else: out+=f"    let mv: @(moves({D()}, mix(unnamed(), {D('n + 1')}))) = std::claims::late(i, n, _);\n"
        out+=f"""    let st = free_step(l, {b}, one({b}, {X}), {D()}, {F}, {D('n + 1')}, Word::Bits(up(v)), {fl}(l, Word::Bits(up(v)), n + 1, i, at, next_shown(n, v, sh)), {nocl('n + 1','i')}, mv);
    let g: @({D('n + 1')} === grown((one({b}, {D()}).at)({b}))) = congr(sym(one_same({b}, {D()})), |z: Part| grown(z));
    let g1 = congr(g, |z: Part| one({b}, z));
    let st1 = subst(g1, |z: Parts| step<Counted>(l, one({b}, {X}), none(), one({b}, {D()}), one({b}, {F}), none(), z, Word::Bits(up(v)), z), st);
    subst(sym(e), |z: Parts| {G('z')}, st1)
}}
"""
    elif kind=="up":
        out+=f"""    let pos = not_zero(n, v, sh, some_v);
    let mv0: @(moves({D()}, mix(owner(i), {D('n + 1')}))) = std::claims::clone(i, n, pos);
    let mv = subst(sym(blank_with({D()})), |z: Part| moves(z, mix(owner(i), {D('n + 1')})), mv0);
    let st = late_step(l, {b}, one({b}, {X}), blank(), {D()}, owner(i), {D('n + 1')}, Word::Bits(up(v)), none(), {fl}(l, Word::Bits(up(v)), n + 1, i, at, next_shown(n, v, sh)), {nocl('n + 1','i')}, mv);
    let g: @({D('n + 1')} === grown((one({b}, {D()}).at)({b}))) = congr(sym(one_same({b}, {D()})), |z: Part| grown(z));
    let g1 = congr(g, |z: Part| one({b}, z));
    let c: @(owner(i) === own_first((one({b}, {D()}).at)({b}))) = congr(sym(one_same({b}, {D()})), |z: Part| own_first(z));
    let c1 = congr(c, |z: Part| one({b}, z));
    let st1 = subst(g1, |z: Parts| step<Counted>(l, one({b}, {X}), one({b}, blank()), one({b}, {D()}), none(), one({b}, owner(i)), z, Word::Bits(up(v)), none()), st);
    let st2 = subst(c1, |z: Parts| step<Counted>(l, one({b}, {X}), one({b}, blank()), one({b}, {D()}), none(), z, more({b}, one({b}, {D()})), Word::Bits(up(v)), none()), st1);
    subst(sym(e), |z: Parts| {G('z')}, st2)
}}
"""
    else:
        fld="end_first" if first else "end_second"
        S1=lambda f,r: f"step<Counted>(l, none(), one({b}, {X}), one({b}, {D()}), none(), one({b}, {f}), one({b}, {r}), Word::Bits(down(v)), none())"
        if isowner:
            mlast=f"subst(sym(ij), |z: Info| moves(mix({X}, {D('1','z')}), mix({END}, {D('0','z')})), std::claims::last(j))"
            mmore=f"subst(sym(ij), |z: Info| moves(mix({X}, {D('n2 + 2','z')}), {D('n2 + 1','z')}), std::claims::drop(j, n2))"
            ij="    let ij: @(i === j) = _;\n"
        else:
            mlast=f"std::claims::weak_last(j, i)"; mmore=f"std::claims::weak_drop(j, i, n2)"; ij=""
        out+=f"""{ij}    let pos: @(n >= 1) = _;
    let up1: @(n === pred(n) + 1) = sym(pred_again(n, pos));
    let ls = less_shown(pred(n), v, subst(up1, |z: Nat| shown(z, {w}), sh));
    let lie = {fl}(l, Word::Bits(down(v)), pred(n), i, at, ls);
    let st: @({S1(f'ended(Lying::Count(n, i), {END})',D('pred(n)'))}) = if c: decide!(n === 1) {{
        let n1: @(n === 1) = _;
        let p0: @(pred(n) === 0) = _;
        let mv0: @(moves(mix({X}, {D('1')}), mix({END}, {D('0')}))) = {mlast};
        let mv1 = subst(sym(n1), |z: Nat| moves(mix({X}, {D('z')}), mix({END}, {D('0')})), mv0);
        let mv2 = subst(sym(p0), |z: Nat| moves(mix({X}, {D()}), mix({END}, {D('z')})), mv1);
        let got = late_step(l, {b}, none(), {X}, {D()}, {END}, {D('pred(n)')}, Word::Bits(down(v)), none(), lie, {nocl('pred(n)','i')}, mv2);
        subst(sym(ended_one(n, i, {END}, n1)), |z: Part| {S1('z',D('pred(n)'))}, got)
    }} else {{
        let n1: @(n !== 1) = _;
        let two: @(n >= 2) = _;
        let n2: Nat = pred(pred(n));
        let a2: @(n === n2 + 2) = two_below(n, two);
        let a1: @(pred(n) === n2 + 1) = one_below(n, two);
        let mv0: @(moves(mix({X}, {D('n2 + 2')}), {D('n2 + 1')})) = {mmore};
        let mv1 = subst(sym(a2), |z: Nat| moves(mix({X}, {D('z')}), {D('n2 + 1')}), mv0);
        let mv2 = subst(sym(a1), |z: Nat| moves(mix({X}, {D()}), {D('z')}), mv1);
        let mv3 = subst(sym(blank_with({D('pred(n)')})), |z: Part| moves(mix({X}, {D()}), z), mv2);
        let got = late_step(l, {b}, none(), {X}, {D()}, blank(), {D('pred(n)')}, Word::Bits(down(v)), none(), lie, {nocl('pred(n)','i')}, mv3);
        subst(sym(ended_more(n, i, {END}, n1)), |z: Part| {S1('z',D('pred(n)'))}, got)
    }};
    let g: @({D('pred(n)')} === shrunk((one({b}, {D()}).at)({b}))) = congr(sym(one_same({b}, {D()})), |z: Part| shrunk(z));
    let g1 = congr(g, |z: Part| one({b}, z));
    let c: @(ended(Lying::Count(n, i), {END}) === {fld}((one({b}, {D()}).at)({b}), {END})) = congr(sym(one_same({b}, {D()})), |z: Part| {fld}(z, {END}));
    let c1 = congr(c, |z: Part| one({b}, z));
    let st1 = subst(g1, |z: Parts| step<Counted>(l, none(), one({b}, {X}), one({b}, {D()}), none(), one({b}, ended(Lying::Count(n, i), {END})), z, Word::Bits(down(v)), none()), st);
    let st2 = subst(c1, |z: Parts| step<Counted>(l, none(), one({b}, {X}), one({b}, {D()}), none(), z, fewer({b}, one({b}, {D()})), Word::Bits(down(v)), none()), st1);
    subst(sym(e), |z: Parts| {G('z')}, st2)
}}
"""
    A,C=("here","other") if first else ("other","here")
    out+=f"""pub logic fn {name}_step({base}, h: @(lies_at(l, {w}, d)), {kp}) -> @({G('d')}) {{
    by_lies(l, {w}, d, {G('d')}, h,
        |n: Nat| |i: Info| |a: @(lies_first(l, {w}, d, n, i))| {name}_{A}({basea}, n, i, a, k),
        |n: Nat| |i: Info| |a: @(lies_second(l, {w}, d, n, i))| {name}_{C}({basea}, n, i, a, k))
}}
"""
out+="""pub logic fn first_bare(n: Nat, i: Info) -> @(!claims(at_first(n, i))) { let q: @(!(!(Lying::None === Lying::None && Many::None === Many::None && Many::None === Many::None && 0 === 0))) = _; q }
pub logic fn second_bare(n: Nat, i: Info) -> @(!claims(at_second(n, i))) { let q: @(!(!(Lying::None === Lying::None && Many::None === Many::None && Many::None === Many::None && 0 === 0))) = _; q }
"""
op("clone","One more handle, beside one that stays with its owner.","grow","owner(j)","j.strong",True,F="owner(j)")
op("downgrade","A weak claim, beside a handle.","grow","owner(j)","second(j.strong)",False,F="unnamed()")
op("again","One more weak claim, beside one.","grow","weak(j)","second(j.strong)",False,F="unnamed()")
op("drop","A handle is given back.","shrink","owner(j)","j.strong",True,END="sole(1, j)")
op("weak_drop","A weak claim is given back.","shrink","weak(j)","second(j.strong)",False,END="sole(2, j)")
op("upgrade","A handle for a weak claim, while there is one.","up","weak(j)","j.strong",True)
open("n2.txt","w").write(out)
