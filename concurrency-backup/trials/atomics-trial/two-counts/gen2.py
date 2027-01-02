BE="(i.recs)(second(i.strong))"; AL="(i.recs)(i.strong)"; CL="i === shell(i), (i.recs)(i.value) === i.held"
AT="Option::Some(atomic_rec<usize>())"
def pt(o="Lying::None",c="Many::None",d="Many::None",t="0",s_="Lying::None",w="Lying::None"): return f"part({o}, {c}, {d}, {t}, {s_}, {w})"
def says(o="f.only",c="f.owners",d="f.weaks",t="0 + f.late",s_="f.strong",w="f.weak"): return f"    let all: @(unfold!(says(b, r, {o}, {c}, {d}, {t}, {s_}, {w}, i, p, k, m))) = h;\n"
def fn(name,pre,P,Q,body): return f"pub logic fn {name}({pre},\n    b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({P}, f), i, p, k, m)))\n    -> @(keeps(Option::Some(b), y.recs, mix({Q}, f))) {{\n{body}}}\n"
def known(ph): # after says: facts for only claim x in phase ph
    s=f"""    let lp = lone_phase({ph}, x, f.only, i, p, _);
    let fo: @(f.only === Lying::None) = _;
    let pn: @(p === Option::Some({ph})) = _;
    let xi: @(x === i) = _;
    let h5 = subst(pn, |z: Option<Nat>| fits(z, k, m, 0 + f.late, {CL}), _);
    let g = one_fit({ph}, k, m, 0 + f.late, {CL}, h5);
    let k0: @(k === 0) = _;
"""
    if ph!=1: s+="    let ne: @(%d !== 1) = _;\n    let m0: @(m === 0) = _;\n"%ph
    s+=f"    let own = same_count(f.owners, i, k, 0, _, k0);\n    let t2 = whole_one();\n"
    s+=f"    let st: @(b.live === true && b.size === i.size && b.align === i.align && r === i.recs) = _;\n"
    return s
SAME="ns: @(y.size === x.size), na: @(y.align === x.align)"
def stand(): return "    let sx: @(x.size === i.size) = congr(xi, |z: Info| z.size);\n    let ax: @(x.align === i.align) = congr(xi, |z: Info| z.align);\n    let s1: @(stands(b, y.recs, y)) = { let w: @(b.live === true && b.size === y.size && b.align === y.align && y.recs === y.recs) = _; w };\n"
W0="count_of_none(f.owners, i, y, own)"
WK="weak_of_none(f.weaks, i, y, same_count(f.weaks, shell(i), m, 0, _, m0))"
out="\n// ---- Changes of what is stored, by whoever has the whole block. ----\n\n"
out+=f"""pub logic fn count_of_none(f: Many, i: Info, j: Info, h: @(count(f, i, 0))) -> @(count(f, j, 0)) {{ let e = count_none(f, i, h); let w: @(0 === 0) = _; let v: @(count(Many::None, j, 0)) = w; subst(sym(e), |z: Many| count(z, j, 0), v) }}
pub logic fn weak_of_none(f: Many, i: Info, j: Info, h: @(count(f, shell(i), 0))) -> @(count(f, shell(j), 0)) {{ count_of_none(f, shell(i), shell(j), h) }}
// Where no count is stored, none lies.
pub logic fn no_lies(f: Lying, r: Option<Rec>, i: Info, n: Nat, h: @(lies(f, r, i, n)), e: @(r !== {AT})) -> @(f === Lying::None) {{
    match f {{ Lying::None => _, Lying::Count(k, j) => {{ let w: @(r === {AT} && k === n && (n >= 1 ==> j === i)) = h; let a: @(r === {AT}) = _; unreachable(_) }}, Lying::Twice => {{ let no: @(true === false) = h; unreachable(_) }} }}
}}
pub logic fn no_lies_second(f: Lying, r: Option<Rec>, i: Info, t: Nat, n: Nat, h: @(lies_second(f, r, i, t, n)), e: @(r !== {AT})) -> @(f === Lying::None && t === 0) {{
    match f {{
        Lying::None => {{ let w: @(r !== {AT} && t === 0) = h; _ }},
        Lying::Count(k, j) => {{ let w: @(r === {AT} && k === n && j.strong === i.strong) = h; let a: @(r === {AT}) = _; unreachable(_) }},
        Lying::Twice => {{ let no: @(true === false) = h; unreachable(_) }},
    }}
}}
pub logic fn none_lies(f: Lying, r: Option<Rec>, i: Info, n: Nat, e: @(f === Lying::None), a: @(r !== {AT})) -> @(lies(f, r, i, n)) {{
    let w: @(lies(Lying::None, r, i, n)) = a;
    subst(sym(e), |z: Lying| lies(z, r, i, n), w)
}}
pub logic fn none_second(f: Lying, r: Option<Rec>, i: Info, t: Nat, n: Nat, e: @(f === Lying::None), a: @(r !== {AT}), z: @(t === 0)) -> @(lies_second(f, r, i, t, n)) {{
    let w: @(r !== {AT} && t === 0) = _;
    let v: @(lies_second(Lying::None, r, i, t, n)) = w;
    subst(sym(e), |z: Lying| lies_second(z, r, i, t, n), v)
}}
// The first count says the same of another description while it is zero.
pub logic fn zero_lies(f: Lying, r: Option<Rec>, i: Info, j: Info, h: @(lies(f, r, i, 0)), s: @(i.strong === j.strong)) -> @(lies(f, r, j, 0)) {{
    match f {{
        Lying::None => {{ let w: @(r !== {AT}) = h; w }},
        Lying::Count(k, q) => {{ let w: @(r === {AT} && k === 0 && (0 >= 1 ==> q === i) && q.strong === i.strong) = h; let no: @(0 >= 1 ==> q === j) = |z: @(0 >= 1)| unreachable(_); let v: @(r === {AT} && k === 0 && (0 >= 1 ==> q === j) && q.strong === j.strong) = _; v }},
        Lying::Twice => {{ let no: @(true === false) = h; unreachable(_) }},
    }}
}}
// The second one only knows where the counts are.
pub logic fn moved_second(f: Lying, r: Option<Rec>, i: Info, j: Info, t: Nat, n: Nat, h: @(lies_second(f, r, i, t, n)), s: @(i.strong === j.strong)) -> @(lies_second(f, r, j, t, n)) {{
    match f {{
        Lying::None => {{ let w: @(r !== {AT} && t === 0) = h; w }},
        Lying::Count(k, q) => {{ let w: @(r === {AT} && k === n && q.strong === i.strong) = h; let e: @(q.strong === i.strong) = _; let g = trans(e, s); let v: @(r === {AT} && k === n && q.strong === j.strong) = _; v }},
        Lying::Twice => {{ let no: @(true === false) = h; unreachable(_) }},
    }}
}}

"""
def na(i,which,name): 
    loc=f"{i}.strong" if which==1 else f"second({i}.strong)"
    return f"{name}: @(({i}.recs)({loc}) !== {AT})"
def at(i,which,name):
    loc=f"{i}.strong" if which==1 else f"second({i}.strong)"
    return f"{name}: @(({i}.recs)({loc}) === {AT})"
# facts about x moved to i
def mv(name,which): 
    loc="z.strong" if which==1 else "second(z.strong)"
    return f"    let {name}i: @((i.recs)({loc.replace('z.','i.')}) !== {AT}) = subst(xi, |z: Info| (z.recs)({loc}) !== {AT}, {name});\n"
YA="(y.recs)(y.strong)"; YB="(y.recs)(second(y.strong))"; YC="y === shell(y), (y.recs)(y.value) === y.held"
nosec=f"    let w1 = no_lies_second(f.weak, {BE}, i, 0 + f.late, 0 + f.late + m + together(p, k), _, bi);\n    let l0: @(0 + f.late === 0) = _;\n"
nofir=f"    let v1 = no_lies(f.strong, {AL}, i, k, _, ai);\n"
def bld(o,c,d,s_,w,ph,n,args): return f"    built(b, y.recs, {o}, {c}, {d}, 0 + f.late, {s_}, {w}, y, {ph}, {n}, {args})\n"
out+="// Anything, while there are no counts.\n"
out+=fn("store_state","x: Info, y: Info, "+SAME+", "+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+na('y',2,'d'),"sole(0, x)","sole(0, y)",
 says(o="lie(Lying::Count(0, x), f.only)")+known(0)+stand()+mv('a',1)+mv('b2',2).replace('b2i','bi')+nosec+nofir+
 bld("lie(Lying::Count(0, y), f.only)","f.owners","f.weaks","f.strong","f.weak","Option::Some(0)","0, 0",f"s1, put_phase(0, y, f.only, y, fo, _), {W0}, {WK}, one_fits(0, 0, 0 + f.late, {YC}, _, _, _), none_lies(f.strong, {YA}, y, 0, _, c), none_second(f.weak, {YB}, y, 0 + f.late, 0 + f.late + 0 + together(Option::Some(0), 0), _, d, l0)"))
out+="// The second count starts with one: the claim that all handles have together.\n"
out+=fn("start_second_state","x: Info, y: Info, "+SAME+", "+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+at('y',2,'d'),"sole(0, x)",pt(o="Lying::Count(0, y)",w="Lying::Count(1, y)"),
 says(o="lie(Lying::Count(0, x), f.only)")+known(0)+stand()+mv('a',1)+mv('b2',2).replace('b2i','bi')+nosec+nofir+
 bld("lie(Lying::Count(0, y), f.only)","f.owners","f.weaks","f.strong","lie(Lying::Count(1, y), f.weak)","Option::Some(0)","0, 0",f"s1, put_phase(0, y, f.only, y, fo, _), {W0}, {WK}, one_fits(0, 0, 0 + f.late, {YC}, _, _, _), none_lies(f.strong, {YA}, y, 0, _, c), put_second(1, y, f.weak, {YB}, y, 0 + f.late, 0 + f.late + 0 + together(Option::Some(0), 0), _, d, _, _)"))
KEEP2="same2: @((y.recs)(second(y.strong)) === (x.recs)(second(x.strong)))"
KEEP1="same1: @((y.recs)(y.strong) === (x.recs)(x.strong))"
def keep2(a,b): # lies_second of i at n -> y
    return f"""    let r2: @({BE} === {YB}) = trans(congr(sym(xi), |z: Info| (z.recs)(second(z.strong))), sym(same2));
    let sy: @(i.strong === y.strong) = trans(congr(sym(xi), |z: Info| z.strong), sym(at));
    let w0 = second_in(f.weak, {BE}, i, 0 + f.late, m, k, p, {a}, pn, _);
    let w1 = moved_second(f.weak, {YB}, i, y, 0 + f.late, 0 + f.late + m + together({a}, k), subst(r2, |z: Option<Rec>| lies_second(f.weak, z, i, 0 + f.late, 0 + f.late + m + together({a}, k)), w0), sy);
    let w2 = same_second(f.weak, {YB}, y, 0 + f.late, 0 + f.late + m + together({a}, k), 0 + f.late, {b}, w1, _, KK);
"""
KK="    let tk: @(together(%s, k) === %d) = subst(sym(k0), |z: Nat| together(%s, z) === %d, _);\n"
out+="// The first count starts with one, and with it the first handle.\n"
out+=fn("start_first_state","x: Info, y: Info, "+SAME+", at: @(y.strong === x.strong), "+na('x',1,'a')+", "+at('y',1,'c')+", "+KEEP2+", full: @((y.recs)(y.value) === y.held)","sole(0, x)",pt(c="Many::Some(0, y)",s_="Lying::Count(1, y)"),
 says(o="lie(Lying::Count(0, x), f.only)")+known(0)+stand()+mv('a',1)+nofir+KK%("Option::Some(0)",1,"Option::Some(0)",1)+"    let t1 = with_owners(1, _);\n"+keep2("Option::Some(0)","0 + f.late + 0 + together(Option::None, 1)").replace("KK","_")+
 "    let ph: @(phase(f.only, y, Option::None)) = subst(sym(fo), |z: Lying| phase(z, y, Option::None), no_only(y));\n"+
 bld("f.only","add(Many::Some(0, y), f.owners)","f.weaks","lie(Lying::Count(1, y), f.strong)","f.weak","Option::None","1, 0",f"s1, ph, put_count(0, y, f.owners, y, 0, 1, {W0}, _, _), {WK}, many_fit(1, 0, 0 + f.late, {YC}, _, never(0, y === shell(y)), given(1 >= 1, (y.recs)(y.value) === y.held, full)), put_lies(1, y, f.strong, {YA}, y, 1, _, c, _, _, _), w2"))
out+="// The value is taken out.\n"
z1=f"""    let r1: @({AL} === {YA}) = trans(congr(sym(xi), |z: Info| (z.recs)(z.strong)), sym(same1));
    let v0: @(lies(f.strong, {AL}, i, 0)) = subst(k0, |z: Nat| lies(f.strong, {AL}, i, z), _);
    let v1 = zero_lies(f.strong, {YA}, i, y, subst(r1, |z: Option<Rec>| lies(f.strong, z, i, 0), v0), trans(congr(sym(xi), |z: Info| z.strong), sym(at)));
"""
out+=fn("take_state","x: Info, y: Info, "+SAME+", at: @(y.strong === x.strong), "+KEEP1+", "+KEEP2+", rest: @(shell(x) === shell(y))","sole(1, x)","sole(1, y)",
 says(o="lie(Lying::Count(1, x), f.only)")+known(1)+stand()+z1+KK%("Option::Some(1)",1,"Option::Some(1)",1)+keep2("Option::Some(1)","0 + f.late + m + together(Option::Some(1), 0)").replace("KK","_")+
 "    let sh: @(shell(i) === shell(y)) = trans(congr(sym(xi), |z: Info| shell(z)), rest);\n"+
 bld("lie(Lying::Count(1, y), f.only)","f.owners","f.weaks","f.strong","f.weak","Option::Some(1)","0, m",f"s1, put_phase(1, y, f.only, y, fo, _), {W0}, subst(sh, |z: Info| count(f.weaks, z, m), _), one_fits(1, m, 0 + f.late, {YC}, _, _, _), v1, w2"))
out+="// The second count ends, once nobody is left.\n"
out+=fn("end_second_state","x: Info, y: Info, q: Info, "+SAME+", at: @(y.strong === x.strong), "+KEEP1+", "+na('y',2,'d'),pt(o="Lying::Count(2, x)",w="Lying::Count(0, q)"),"sole(2, y)",
 says(o="lie(Lying::Count(2, x), f.only)",w="lie(Lying::Count(0, q), f.weak)")+known(2)+stand()+z1+f"    let l = lone_second(0, q, f.weak, {BE}, i, 0 + f.late, 0 + f.late + m + together(p, k), _);\n    let l0: @(0 + f.late === 0) = _;\n"+
 bld("lie(Lying::Count(2, y), f.only)","f.owners","f.weaks","f.strong","f.weak","Option::Some(2)","0, 0",f"s1, put_phase(2, y, f.only, y, fo, _), {W0}, {WK}, one_fits(2, 0, 0 + f.late, {YC}, _, _, _), v1, none_second(f.weak, {YB}, y, 0 + f.late, 0 + f.late + 0 + together(Option::Some(2), 0), _, d, l0)"))
out+="// So does the first.\n"
out+=fn("end_first_state","x: Info, y: Info, q: Info, "+SAME+", at: @(y.strong === x.strong), "+KEEP2+", "+na('y',1,'d'),pt(o="Lying::Count(2, x)",s_="Lying::Count(0, q)"),"sole(2, y)",
 says(o="lie(Lying::Count(2, x), f.only)",s_="lie(Lying::Count(0, q), f.strong)")+known(2)+stand()+f"    let l = lone_lies(0, q, f.strong, {AL}, i, k, _);\n"+KK%("Option::Some(2)",0,"Option::Some(2)",0)+keep2("Option::Some(2)","0 + f.late + 0 + together(Option::Some(2), 0)").replace("KK","_")+
 bld("lie(Lying::Count(2, y), f.only)","f.owners","f.weaks","f.strong","f.weak","Option::Some(2)","0, 0",f"s1, put_phase(2, y, f.only, y, fo, _), {W0}, {WK}, one_fits(2, 0, 0 + f.late, {YC}, _, _, _), none_lies(f.strong, {YA}, y, 0, _, d), w2"))
out+="// Without counts it is as if it were new.\n"
out+=fn("fresh_state","x: Info, y: Info, "+SAME+", "+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+na('y',2,'d'),"sole(2, x)","sole(0, y)",
 says(o="lie(Lying::Count(2, x), f.only)")+known(2)+stand()+mv('a',1)+mv('b2',2).replace('b2i','bi')+nosec+nofir+
 bld("lie(Lying::Count(0, y), f.only)","f.owners","f.weaks","f.strong","f.weak","Option::Some(0)","0, 0",f"s1, put_phase(0, y, f.only, y, fo, _), {W0}, {WK}, one_fits(0, 0, 0 + f.late, {YC}, _, _, _), none_lies(f.strong, {YA}, y, 0, _, c), none_second(f.weak, {YB}, y, 0 + f.late, 0 + f.late + 0 + together(Option::Some(0), 0), _, d, l0)"))
open('/tmp/arc2/m2.txt','w').write(out)
