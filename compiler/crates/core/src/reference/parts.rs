// Place and hold rules, mirrored by Proverb.Check in Lean.
fn static_of<'a>(prog: &'a Program, x: &str) -> Chk<&'a StaticDecl> {
    let d = prog
        .static_(x)
        .ok_or_else(|| format!("unknown static {x}"))?;
    if d.is_mut {
        return Err(format!("static mut {x} is not a place"));
    }
    Ok(d)
}
fn root_of(prog: &Program, s: &Sym, r: &Root) -> Chk<(Ty, Content)> {
    match r {
        Root::Loc(x) => s.local(x),
        Root::Stat(x) => {
            let d = static_of(prog, x)?;
            Ok((d.ty.clone(), Content::Flat(FC::Whole(d.init.clone()))))
        }
    }
}
fn elem_ty(t: &Ty) -> Chk<Ty> {
    match t {
        Ty::Array(t, _) | Ty::Slice(t) => Ok((**t).clone()),
        _ => Err("not an array or slice".into()),
    }
}
fn ix_term(s: &Sym, i: &Ix) -> Chk<Term> {
    match i {
        Ix::Lit(n) => Ok(Term::Nat(*n)),
        Ix::Loc(x) => match s.local(x)? {
            (Ty::Int(32), Content::Flat(FC::Whole(t))) => Ok(t),
            _ => Err(format!("index {x} is not a whole integer")),
        },
    }
}
fn len_term(ty: &Ty, t: &Term) -> Chk<Term> {
    match ty {
        Ty::Array(_, n) => Ok(Term::Nat(*n)),
        Ty::Slice(_) => Ok(app(Term::Const("len".into()), t.clone())),
        _ => Err("length of a non-sequence".into()),
    }
}
fn whole_root(prog: &Program, s: &Sym, r: &Root) -> Chk<(Ty, Term)> {
    let (ty, c) = root_of(prog, s, r)?;
    match c.norm() {
        Content::Flat(FC::Whole(t)) => Ok((ty, t)),
        _ => Err(format!("{} is not whole", r.name())),
    }
}
fn part_term(prog: &Program, s: &Sym, p: &Place) -> Chk<(Term, Term)> {
    match p {
        Place::Elem(r, i) => {
            let (ty, t) = whole_root(prog, s, r)?;
            let i = ix_term(s, i)?;
            let n = len_term(&ty, &t)?;
            if !provable(&s.facts, &Term::mk2("lt", i.clone(), n)) {
                return Err("element index is not proved in bounds".into());
            }
            Ok((Term::mk2("index", t.clone(), i), t))
        }
        Place::Range(r, lo, hi) => {
            let (ty, t) = whole_root(prog, s, r)?;
            let l = ix_term(s, lo)?;
            let h = ix_term(s, hi)?;
            let n = len_term(&ty, &t)?;
            if !provable(&s.facts, &Term::mk2("le", l.clone(), h.clone()))
                || !provable(&s.facts, &Term::mk2("le", h.clone(), n))
            {
                return Err("range is not proved in bounds".into());
            }
            Ok((
                app(app(app(Term::Const("slice".into()), t.clone()), l), h),
                t,
            ))
        }
        _ => Err("not an element or range".into()),
    }
}
fn update_part(prog: &Program, s: Sym, p: &Place, v: Term) -> Chk<Sym> {
    match p {
        Place::Loc(x) => Ok(s.set_local(x, Content::Flat(FC::Whole(v)))),
        Place::Field(x, f) => {
            let (ty, c) = s.local(x)?;
            if let Content::Flat(FC::Whole(t)) = c {
                if fields_of(prog, &ty)?.iter().any(|(_, ft)| ft.mentions(f))
                    || invariants(prog, &ty).iter().any(|q| q.mentions(f))
                {
                    return Err(format!("{x}.{f} has dependent siblings: unpack {x} first"));
                }
                Ok(s.set_local(
                    x,
                    Content::Flat(FC::Whole(Term::mk2(&format!("set.{f}"), t, v))),
                ))
            } else {
                set_fc(prog, s, p, FC::Whole(v))
            }
        }
        Place::Elem(Root::Loc(x), i) => {
            let (_, t) = whole_root(prog, &s, &Root::Loc(x.clone()))?;
            let i = ix_term(&s, i)?;
            Ok(s.set_local(
                x,
                Content::Flat(FC::Whole(app(
                    app(app(Term::Const("update".into()), t), i),
                    v,
                ))),
            ))
        }
        Place::Range(Root::Loc(x), lo, hi) => {
            let (_, t) = whole_root(prog, &s, &Root::Loc(x.clone()))?;
            let l = ix_term(&s, lo)?;
            let h = ix_term(&s, hi)?;
            Ok(s.set_local(
                x,
                Content::Flat(FC::Whole(app(
                    app(app(app(Term::Const("splice".into()), t), l), h),
                    v,
                ))),
            ))
        }
        _ => Err("static storage is never changed".into()),
    }
}
fn overlaps(s: &Sym, p: &Place, q: &Place) -> bool {
    if p.root() != q.root() || p.is_static() != q.is_static() {
        return false;
    }
    let cmp = |op: &str, i: &Ix, j: &Ix| match (ix_term(s, i), ix_term(s, j)) {
        (Ok(a), Ok(b)) => provable(&s.facts, &Term::mk2(op, a, b)),
        _ => false,
    };
    match (p, q) {
        (Place::Field(_, f), Place::Field(_, g)) => f == g,
        (Place::Elem(_, i), Place::Elem(_, j)) => !cmp("ne", i, j),
        (Place::Elem(_, i), Place::Range(_, l, h)) | (Place::Range(_, l, h), Place::Elem(_, i)) => {
            !(cmp("lt", i, l) || cmp("le", h, i))
        }
        (Place::Range(_, l, h), Place::Range(_, a, b)) => !(cmp("le", h, a) || cmp("le", b, l)),
        _ => true,
    }
}
fn hold_check(s: &Sym, q: &Place, reading: bool) -> Chk<()> {
    for h in &s.holds {
        for (p, m) in &h.keeps {
            if overlaps(s, q, p) && (*m == Mode::Mut || !reading) {
                return Err(format!("{q:?} is held while {} lasts", h.name));
            }
        }
    }
    lent_check(s, q.root(), reading)
}
fn pinned<'a>(s: &'a Sym, k: &str) -> Option<&'a Hold> {
    s.holds
        .iter()
        .find(|h| h.token.as_ref().is_some_and(|(t, _)| t == k))
}
fn declare(mut s: Sym, x: &str, ty: Ty, c: Content) -> Chk<Sym> {
    if s.has_local(x) {
        return Err(format!("{x} is already declared"));
    }
    s.g.push((x.into(), ty, c));
    Ok(s)
}
