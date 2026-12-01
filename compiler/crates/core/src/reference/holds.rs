fn hold_stmt(env: &Env, stmt: &Stmt, s: Sym, a: Aux) -> Chk<(Option<Sym>, Aux)> {
    match stmt {
        Stmt::Hold(x, m, p) => {
            if *m == Mode::Val {
                return Err("a hold must borrow".into());
            }
            if *m == Mode::Mut && (env.mode_of(&s, p.root()) == Some(Mode::Shr) || p.is_static()) {
                return Err("mutable hold of read-only storage".into());
            }
            hold_check(&s, p, *m == Mode::Shr)?;
            let ty = place_ty(env.prog, &s, p)?;
            let FC::Whole(t) = read_fc(env.prog, &s, p)? else {
                return Err("hold of non-whole place".into());
            };
            let mut s = declare(s, x, ty, Content::Flat(FC::Whole(t)))?;
            s.holds.push(Hold {
                name: x.clone(),
                mode: *m,
                keeps: vec![(p.clone(), *m)],
                path: Some(p.clone()),
                permissions: vec![],
                finals: vec![],
                entered: false,
                token: None,
            });
            Ok((Some(s), a))
        }
        Stmt::HoldCall(x, f, args, largs, binds) => {
            let (r, ty, s, a, finals) =
                call_kind(env, s, a, f, args, largs, binds, CallKind::Accessor)?;
            let mode = env.prog.fn_(f).ok_or("unknown accessor")?.ret_mode;
            let keeps = args
                .iter()
                .filter_map(|a| match a {
                    Arg::Shr(p) => Some((p.clone(), Mode::Shr)),
                    Arg::Mut(p) => Some((p.clone(), Mode::Mut)),
                    _ => None,
                })
                .collect();
            let mut s = declare(s, x, ty, Content::Flat(FC::Whole(r)))?;
            let permissions = largs
                .iter()
                .filter_map(|a| match a {
                    LArg::Shr(k) => Some((k.clone(), Mode::Shr)),
                    LArg::Mut(k) => Some((k.clone(), Mode::Mut)),
                    _ => None,
                })
                .collect();
            s.holds.push(Hold {
                name: x.clone(),
                mode,
                keeps,
                permissions,
                path: None,
                finals,
                entered: false,
                token: None,
            });
            Ok((Some(s), a))
        }
        Stmt::Release(x) => {
            let h = s
                .holds
                .iter()
                .find(|h| h.name == *x)
                .cloned()
                .ok_or("release without a hold")?;
            if s.holds
                .iter()
                .any(|g| g.name != *x && g.keeps.iter().any(|(q, _)| q.root() == x))
            {
                return Err("release while another hold depends on this one".into());
            }
            if let Some((k, _)) = &h.token
                && lookup(&s.l, k).is_some()
            {
                return Err("release before scope exit".into());
            }
            let t = match s.local(x)?.1.norm() {
                Content::Flat(FC::Whole(t)) => Some(t),
                _ => None,
            };
            if h.mode == Mode::Mut && t.is_none() {
                return Err("mutable hold is not whole at release".into());
            }
            let mut s = s;
            s.g.retain(|(y, _, _)| y != x);
            s.holds.retain(|h| h.name != *x);
            if h.mode == Mode::Mut {
                let t = t.ok_or("missing mutable content")?;
                if let Some(p) = h.path {
                    s = update_part(env.prog, s, &p, t)?;
                } else {
                    s.facts.extend(
                        h.finals
                            .iter()
                            .map(|p| p.subst_many(&[("final result".into(), t.clone())])),
                    );
                }
            }
            Ok((Some(s), a))
        }
        Stmt::Enter(v, f, x, binds) => {
            let h = s
                .holds
                .iter()
                .find(|h| h.name == *x)
                .ok_or("scope enter needs a held place")?;
            if h.mode != Mode::Shr || h.entered {
                return Err("scope must enter an unentered shared hold".into());
            }
            let ex = env
                .prog
                .scopes
                .iter()
                .find(|(e, _)| e == f)
                .map(|(_, ex)| ex.clone())
                .ok_or("function does not implement Scope::enter")?;
            let k = binds.last().ok_or("scope token is not named")?.clone();
            let (r, ty, s, a, _) = call_kind(
                env,
                s,
                a,
                f,
                &[Arg::Shr(Place::Loc(x.clone()))],
                &[],
                binds,
                CallKind::Enter,
            )?;
            let mut s = declare(s, v, ty, Content::Flat(FC::Whole(r)))?;
            for h in &mut s.holds {
                if h.name == *x {
                    h.entered = true;
                    h.token = Some((k.clone(), ex.clone()));
                }
            }
            Ok((Some(s), a))
        }
        _ => Err("expected a hold statement".into()),
    }
}
