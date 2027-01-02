def pt(o="Lying::None",c="Many::None",d="Many::None",t="0",s_="Lying::None",w="Lying::None"): return f"part({o}, {c}, {d}, {t}, {s_}, {w})"
out="""
// ---- The steps, for whatever else is out. ----

// May `p` become `q` while what is stored goes from `r` to `s`?
pub logic fn changes(p: Part, q: Part, r: Loc -> Option<Rec>, s: Loc -> Option<Rec>) -> Prop { turns(p, q, r, s) }
pub logic fn changes_at(p: Part, q: Part, r: Loc -> Option<Rec>, s: Loc -> Option<Rec>, h: @(changes(p, q, r, s)), b: Option<Block>, f: Part, k: @(Part::keeps(b, r, <Part as Charter>::join(p, f)))) -> @(Part::keeps(b, s, <Part as Charter>::join(q, f))) {
    let all: @(forall |b: Option<Block>| forall |f: Part| keeps(b, r, mix(p, f)) ==> keeps(b, s, mix(q, f))) = h;
    all(b)(f)(k)
}
// The same while nothing that is stored changes.
pub logic fn moves(p: Part, q: Part) -> Prop { forall |r: Loc -> Option<Rec>| changes(p, q, r, r) }
pub logic fn moves_at(p: Part, q: Part, h: @(moves(p, q)), b: Option<Block>, r: Loc -> Option<Rec>, f: Part, k: @(Part::keeps(b, r, <Part as Charter>::join(p, f)))) -> @(Part::keeps(b, r, <Part as Charter>::join(q, f))) {
    let all: @(forall |r: Loc -> Option<Rec>| changes(p, q, r, r)) = h;
    changes_at(p, q, r, r, all(r), b, f, k)
}

pub logic fn not_blank(p: Part, some: @(!(p.only === Lying::None && p.owners === Many::None && p.strong === Lying::None && p.weak === Lying::None)), f: Part) -> @(mix(p, f) !== blank()) {
    if e: classical!(mix(p, f) === blank()) {
        let a: @(lie(p.only, f.only) === Lying::None) = subst(sym(e), |z: Part| z.only === Lying::None, _);
        let b: @(add(p.owners, f.owners) === Many::None) = subst(sym(e), |z: Part| z.owners === Many::None, _);
        let c: @(lie(p.strong, f.strong) === Lying::None) = subst(sym(e), |z: Part| z.strong === Lying::None, _);
        let d: @(lie(p.weak, f.weak) === Lying::None) = subst(sym(e), |z: Part| z.weak === Lying::None, _);
        let a1 = lie_some(p.only, f.only);
        let b1 = add_some(p.owners, f.owners);
        let c1 = lie_some(p.strong, f.strong);
        let d1 = lie_some(p.weak, f.weak);
        unreachable(_)
    } else { e }
}
"""
AT="Option::Some(atomic_rec<usize>())"
SAME="ns: @(y.size === x.size), na: @(y.align === x.align)"
def na(i,which,name): 
    loc=f"{i}.strong" if which==1 else f"second({i}.strong)"
    return f"{name}: @(({i}.recs)({loc}) !== {AT})"
def at(i,which,name):
    loc=f"{i}.strong" if which==1 else f"second({i}.strong)"
    return f"{name}: @(({i}.recs)({loc}) === {AT})"
K1="same1: @((y.recs)(y.strong) === (x.recs)(x.strong))"; K2="same2: @((y.recs)(second(y.strong)) === (x.recs)(second(x.strong)))"
ats="at: @(y.strong === x.strong)"
def some(kind):
    lits={"only":"Lying::Count(0, j)"}
    return kind
def wrap(doc,name,pre,args,P,Q,mem,wit):
    # wit: (type, constructor expr) shows that P is not empty
    global out
    r="x.recs" if mem else "r"; s="y.recs" if mem else "r"
    head=f"    let some: @(!(({P}).only === Lying::None && ({P}).owners === Many::None && ({P}).strong === Lying::None && ({P}).weak === Lying::None)) = {{ let no: @({wit}) = _; _ }};\n"
    body=f"turn_by({P}, {Q}, {r}, {s}, |f: Part| not_blank({P}, some, f),\n        |b: Block| |f: Part| |i: Info| |p: Option<Nat>| |k: Nat| |m: Nat| |h: @(state(b, {r}, mix({P}, f), i, p, k, m))| {name}_state({args}, b, {r}, f, i, p, k, m, h))"
    if mem: out+=f"// {doc}\npub logic fn {name}({pre}) -> @(changes({P}, {Q}, x.recs, y.recs)) {{\n{head}    {body}\n}}\n"
    else: out+=f"// {doc}\npub logic fn {name}({pre}) -> @(moves({P}, {Q})) {{\n{head}    let all: @(forall |r: Loc -> Option<Rec>| changes({P}, {Q}, r, r)) = |r: Loc -> Option<Rec>| {body};\n    all\n}}\n"
O="Many::Some(0, j) !== Many::None"
def L(e): return f"{e} !== Lying::None"
wrap("One more handle.","clone","j: Info, n: Nat, pos: @(n >= 1)","j, n, pos","at_first(n, j)",pt(c="Many::Some(0, j)",s_="Lying::Count(n + 1, j)"),0,L("Lying::Count(n, j)"))
wrap("One less, not the last.","drop","j: Info, n: Nat","j, n",pt(c="Many::Some(0, j)",s_="Lying::Count(n + 2, j)"),"at_first(n + 1, j)",0,O)
wrap("The last one.","last","j: Info","j",pt(c="Many::Some(0, j)",s_="Lying::Count(1, j)"),pt(o="Lying::Count(1, j)",s_="Lying::Count(0, j)"),0,O)
wrap("One more weak claim, which says nothing yet.","late","j: Info, n: Nat, pos: @(n >= 1)","j, n, pos","at_second(n, j)",pt(t="1",w="Lying::Count(n + 1, j)"),0,L("Lying::Count(n, j)"))
wrap("Beside a handle it can be named.","name","j: Info","j",pt(c="Many::Some(0, j)",t="1"),pt(c="Many::Some(0, j)",d="Many::Some(0, shell(j))"),0,O)
out=out.replace("\n// The value is taken","\n// The value is taken")
wrap("One weak claim less, not the last.","weak_drop","j: Info, q: Info, n: Nat","j, q, n",pt(d="Many::Some(0, j)",w="Lying::Count(n + 2, q)"),"at_second(n + 1, q)",0,L("Lying::Count(n + 2, q)"))
wrap("The last one.","weak_last","j: Info, q: Info","j, q",pt(d="Many::Some(0, j)",w="Lying::Count(1, q)"),pt(o="Lying::Count(2, j)",w="Lying::Count(0, q)"),0,L("Lying::Count(1, q)"))
wrap("Without the value, the last handle is a weak claim.","gone","j: Info, clean: @(j === shell(j))","j, clean",pt(o="Lying::Count(1, j)"),pt(d="Many::Some(0, j)"),0,L("Lying::Count(1, j)"))
X="x: Info, y: Info, "+SAME+", "
wrap("Anything is stored, while there are no counts.","store",X+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+na('y',2,'d'),"x, y, ns, na, a, b2, c, d","sole(0, x)","sole(0, y)",1,L("Lying::Count(0, x)"))
wrap("The second count starts.","start_second",X+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+at('y',2,'d'),"x, y, ns, na, a, b2, c, d","sole(0, x)",pt(o="Lying::Count(0, y)",w="Lying::Count(1, y)"),1,L("Lying::Count(0, x)"))
wrap("The first count starts, with a handle.","start_first",X+ats+", "+na('x',1,'a')+", "+at('y',1,'c')+", "+K2+", full: @((y.recs)(y.value) === y.held)","x, y, ns, na, at, a, c, same2, full","sole(0, x)",pt(c="Many::Some(0, y)",s_="Lying::Count(1, y)"),1,L("Lying::Count(0, x)"))
wrap("The value is taken out.","take",X+ats+", "+K1+", "+K2+", rest: @(shell(x) === shell(y))","x, y, ns, na, at, same1, same2, rest","sole(1, x)","sole(1, y)",1,L("Lying::Count(1, x)"))
wrap("The second count ends.","end_second","x: Info, y: Info, q: Info, "+SAME+", "+ats+", "+K1+", "+na('y',2,'d'),"x, y, q, ns, na, at, same1, d",pt(o="Lying::Count(2, x)",w="Lying::Count(0, q)"),"sole(2, y)",1,L("Lying::Count(2, x)"))
wrap("The first count ends.","end_first","x: Info, y: Info, q: Info, "+SAME+", "+ats+", "+K2+", "+na('y',1,'d'),"x, y, q, ns, na, at, same2, d",pt(o="Lying::Count(2, x)",s_="Lying::Count(0, q)"),"sole(2, y)",1,L("Lying::Count(2, x)"))
wrap("Without counts the block is as if it were new.","fresh",X+na('x',1,'a')+", "+na('x',2,'b2')+", "+na('y',1,'c')+", "+na('y',2,'d'),"x, y, ns, na, a, b2, c, d","sole(2, x)","sole(0, y)",1,L("Lying::Count(2, x)"))
# naming beside a weak claim: P has only weaks and late, so it is not blank for another reason
P=pt(d="Many::Some(0, j)",t="1"); Q=pt(d="Many::Some(1, j)")
out+=f"""// Beside a weak claim an unnamed one can be named too.
pub logic fn again(j: Info) -> @(moves({P}, {Q})) {{
    let some: @(forall |f: Part| mix({P}, f) !== blank()) = |f: Part| not_late(j, f);
    let all: @(forall |r: Loc -> Option<Rec>| changes({P}, {Q}, r, r)) = |r: Loc -> Option<Rec>| turn_by({P}, {Q}, r, r, some,
        |b: Block| |f: Part| |i: Info| |p: Option<Nat>| |k: Nat| |m: Nat| |h: @(state(b, r, mix({P}, f), i, p, k, m))| again_state(j, b, r, f, i, p, k, m, h));
    all
}}
pub logic fn not_late(j: Info, f: Part) -> @(mix({P}, f) !== blank()) {{
    if e: classical!(mix({P}, f) === blank()) {{ let a: @(1 + f.late === 0) = subst(sym(e), |z: Part| z.late === 0, _); unreachable(_) }} else {{ e }}
}}

// ---- What a holder knows of the counts. ----

// `n` is at least one, and the count is for the same block contents.
pub logic fn owner_state(j: Info, n: Nat, q: Info, b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({pt(c="Many::Some(0, j)",s_="Lying::Count(n, q)")}, f), i, p, k, m)))
    -> @(n >= 1 && q === j) {{
    let all: @(unfold!(says(b, r, f.only, add(Many::Some(0, j), f.owners), f.weaks, 0 + f.late, lie(Lying::Count(n, q), f.strong), f.weak, i, p, k, m))) = h;
    let o = counted(0, j, f.owners, i, k, _);
    let l = lone_lies(n, q, f.strong, (i.recs)(i.strong), i, k, _);
    let kp: @(k >= 1) = _;
    let then: @(k >= 1 ==> q === i) = _;
    let qi: @(q === i) = then(kp);
    let ji: @(j === i) = _;
    let qj = trans(qi, sym(ji));
    _
}}
pub logic fn weak_state(j: Info, n: Nat, q: Info, b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({pt(d="Many::Some(0, j)",w="Lying::Count(n, q)")}, f), i, p, k, m)))
    -> @(n >= 1) {{
    let all: @(unfold!(says(b, r, f.only, f.owners, add(Many::Some(0, j), f.weaks), 0 + f.late, f.strong, lie(Lying::Count(n, q), f.weak), i, p, k, m))) = h;
    let o = counted(0, j, f.weaks, shell(i), m, _);
    let l = lone_second(n, q, f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, 0 + f.late + m + together(p, k), _);
    _
}}
pub logic fn owner_weak_state(j: Info, n: Nat, q: Info, b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({pt(c="Many::Some(0, j)",w="Lying::Count(n, q)")}, f), i, p, k, m)))
    -> @(n >= 1) {{
    let all: @(unfold!(says(b, r, f.only, add(Many::Some(0, j), f.owners), f.weaks, 0 + f.late, f.strong, lie(Lying::Count(n, q), f.weak), i, p, k, m))) = h;
    let o = counted(0, j, f.owners, i, k, _);
    let l = lone_second(n, q, f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, 0 + f.late + m + together(p, k), _);
    let c = owned(p, k, m, 0 + f.late, i === shell(i), (i.recs)(i.value) === i.held, _, _);
    let pn: @(p === Option::None) = _;
    let w0 = second_in(f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, m, k, p, Option::None, pn, second_kept(n, q, f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, 0 + f.late + m + together(p, k), _));
    let t: @(together(p, k) === 1) = trans(congr(pn, |z: Option<Nat>| together(z, k)), with_owners(k, _));
    _
}}
// What a handle and a weak claim to the same block say of each other.
pub logic fn both_state(j: Info, w: Info, b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({pt(c="Many::Some(0, j)",d="Many::Some(0, w)")}, f), i, p, k, m)))
    -> @(w === shell(j)) {{
    let all: @(unfold!(says(b, r, f.only, add(Many::Some(0, j), f.owners), add(Many::Some(0, w), f.weaks), 0 + f.late, f.strong, f.weak, i, p, k, m))) = h;
    let o = counted(0, j, f.owners, i, k, _);
    let g = counted(0, w, f.weaks, shell(i), m, _);
    let ji: @(j === i) = _;
    let ws: @(w === shell(i)) = _;
    trans(ws, sym(congr(ji, |z: Info| shell(z))))
}}
// A handle knows that the value is there, and what is stored.
pub logic fn full_state(j: Info, b: Block, r: Loc -> Option<Rec>, f: Part, i: Info, p: Option<Nat>, k: Nat, m: Nat, h: @(state(b, r, mix({pt(c="Many::Some(0, j)")}, f), i, p, k, m)))
    -> @((j.recs)(j.value) === j.held && r === j.recs && b.live === true && b.size === j.size && b.align === j.align) {{
    let all: @(unfold!(says(b, r, f.only, add(Many::Some(0, j), f.owners), f.weaks, 0 + f.late, f.strong, f.weak, i, p, k, m))) = h;
    let o = counted(0, j, f.owners, i, k, _);
    let ji: @(j === i) = _;
    let c = owned(p, k, m, 0 + f.late, i === shell(i), (i.recs)(i.value) === i.held, _, _);
    let st: @(b.live === true && b.size === i.size && b.align === i.align && r === i.recs) = _;
    let fu: @((i.recs)(i.value) === i.held) = _;
    subst(sym(ji), |z: Info| (z.recs)(z.value) === z.held && r === z.recs && b.live === true && b.size === z.size && b.align === z.align, _)
}}
"""
# simplify owner_weak_state: drop the detour
out=out.replace("    let w0 = second_in(f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, m, k, p, Option::None, pn, second_kept(n, q, f.weak, (i.recs)(second(i.strong)), i, 0 + f.late, 0 + f.late + m + together(p, k), _));\n","")
open('/tmp/arc2/m3.txt','w').write(out)
