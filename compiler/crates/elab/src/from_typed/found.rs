//! What a path of a `match` proves of the matched value (`ops.matches`,
//! `ops.match.named`).
//!
//! A path to an arm found the values it took apart to be variants, tested
//! numbers, and came to guards. Each of those has a proof in scope. An arm
//! that a `matches!` or a named pattern leads to knows a proposition, that the
//! value matches the pattern or that it does not, and [`Body::found_proof`]
//! writes its proof out of those, following the pattern. So the proof depends
//! on what the path tested and on nothing else that is known of the value, and
//! no search has to find it. Two parts are left to the search: a comparison
//! that the path decided by another one (`x === 3` where it found `x === 5`),
//! and a guard whose test does not itself prove what it states.

use super::conditions::{lemma, not, tested};
use super::term::{self, Along, args_of, beta_head, is_const, split_last};
use super::{Body, R, Values, map_now, ranges};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_typed as t;
use std::sync::Arc;

/// What a path of a `match` found.
pub(super) enum Found {
    /// The value in `place` is a variant (`core.check.case`): `h` proves it,
    /// and names the payload `{h}.0`, .., which is in `payload`.
    Variant {
        place: c::Place,
        h: String,
        variant: String,
        payload: Vec<c::Place>,
    },
    /// The number in `place` compares with `value` by `op` or, where not
    /// `holds`, does not, by `h`. It is one of `known`.
    Number {
        place: c::Place,
        op: t::PrimOp,
        value: u128,
        holds: bool,
        h: String,
        known: Values,
    },
    /// A guard of the arm `arm` came to `holds`, by `proof`, where the guard
    /// states a proposition. The proof reads the arm's bindings, each by its
    /// name in `bound`, which are gone where the guard fails.
    Guard {
        arm: usize,
        holds: bool,
        proof: Option<c::Tm>,
        bound: Vec<(t::LocalId, String)>,
    },
}

/// The pattern of the arm `arm`, matched with the value in `place`, and how
/// many entries of [`Body::found`] are of enclosing `match`es.
#[derive(Clone)]
pub(super) struct Matched<'e> {
    pub(super) pat: &'e t::Pat,
    pub(super) arm: usize,
    pub(super) place: c::Place,
    pub(super) outer: usize,
}

/// Whether a proposition holds on the path, with the proof of it or of its
/// negation; `None` where the path did not find that out.
type Verdict = Option<(bool, c::Tm)>;

/// The value a part of the pattern is matched with.
enum At {
    /// One the path could test: its place, and its snapshot.
    Here {
        place: c::Place,
        snapshot: c::TmTree,
    },
    /// A part of one that the path did not take apart: its model.
    Within(c::Tm),
}

/// A field of a value taken apart, with the pattern for it if there is one.
type FieldAt<'a> = (Option<&'a t::Pat>, &'a At);

/// Where [`Body::matches`] has got to in a pattern.
struct Walk<'e> {
    matched: &'e Matched<'e>,
    /// The bindings of the pattern so far, each with its snapshot.
    bound: Vec<(t::LocalId, c::TmTree)>,
    /// The guards that the path came to and that are read already.
    guards: usize,
}

/// The rest of a pattern, given the proposition that it matches, and whether
/// all before it does.
type Rest<'b, 'r> = dyn FnMut(&mut Body<'b>, &mut Walk<'_>, c::Tm, bool) -> R<Verdict> + 'r;

impl<'b> Body<'b> {
    /// `pat`, of the arm `arm` of a `match` here, for the value in `place`.
    pub(super) fn matched_value<'e>(
        &self,
        pat: &'e t::Pat,
        arm: usize,
        place: &c::Place,
    ) -> Matched<'e> {
        Matched {
            pat,
            arm,
            place: place.clone(),
            outer: self.found.len(),
        }
    }

    /// Run `f` where the path has `found`.
    pub(super) fn having_found<T>(
        &mut self,
        found: Found,
        f: impl FnOnce(&mut Self) -> R<T>,
    ) -> R<T> {
        self.found.push(found);
        let out = f(self);
        self.found.pop();
        out
    }

    /// A proof, on the path here, of `prop`, that the value of `matched`
    /// matches its pattern and guard, or that it does not where not `holds`.
    pub(super) fn found_proof(
        &mut self,
        prop: c::Tm,
        holds: bool,
        matched: &Matched<'_>,
    ) -> R<c::Tm> {
        if let View::LetE { value, body, .. } = self.st.tm_view(prop)
            && let snapshot = match self.st.tm_view(value) {
                View::Model { t, .. } => t,
                _ => value,
            }
            && let snapshot = c::tree::tree(self.st, snapshot)
        {
            let tests = c::terms::instantiate(self.st, body, value);
            let at = At::Here {
                place: matched.place.clone(),
                snapshot,
            };
            let mut walk = Walk {
                matched,
                bound: vec![],
                guards: 0,
            };
            let guard =
                &mut |fx: &mut Self, w: &mut Walk<'_>, prop, sure| fx.guard_verdict(w, prop, sure);
            let verdict = self.matches(&mut walk, tests, matched.pat, &at, true, guard)?;
            if let Some((_, proof)) = verdict.filter(|(value, _)| *value == holds) {
                return Ok(proof);
            }
        }
        self.search_for(prop, holds)
    }

    /// A proof of `prop`, or of its negation where not `holds`, that is left
    /// to the search.
    fn search_for(&mut self, prop: c::Tm, holds: bool) -> R<c::Tm> {
        let goal = match holds {
            true => prop,
            false => not(self.st, prop),
        };
        let goal = self.read_again(goal);
        let (x, hole) = (self.fresh("found"), self.hole());
        self.let_known(x.clone(), goal, hole);
        Ok(mk::var(self.st, &x))
    }

    /// Whether the value `at` matches `pat`, and then `rest`: `prop` states
    /// that, as `shape_prop` wrote it. Everything before it is known to match
    /// if `sure`.
    fn matches(
        &mut self,
        w: &mut Walk<'_>,
        prop: c::Tm,
        pat: &t::Pat,
        at: &At,
        sure: bool,
        rest: &mut Rest<'b, '_>,
    ) -> R<Verdict> {
        match &pat.kind {
            // such a value's pattern is a case on its snapshot, which the
            // search opens
            t::PatKind::Struct { .. } | t::PatKind::Variant { .. }
                if self.tys.holds_snapshots(pat.ty) =>
            {
                Ok(None)
            }
            t::PatKind::Wild => rest(self, w, prop, sure),
            t::PatKind::Deref(inner) => self.matches(w, prop, inner, at, sure, rest),
            t::PatKind::Bind { local, sub, .. } => {
                let View::LetE { value, body, .. } = self.st.tm_view(prop) else {
                    return Ok(None);
                };
                let prop = c::terms::instantiate(self.st, body, value);
                let bound = w.bound.len();
                if let At::Here { snapshot, .. } = at {
                    w.bound.push((*local, snapshot.clone()));
                }
                let verdict = match sub {
                    None => rest(self, w, prop, sure),
                    Some(sub) => self.matches(w, prop, sub, at, sure, rest),
                };
                w.bound.truncate(bound);
                verdict
            }
            t::PatKind::Lit(t::Lit::Bool(value)) => {
                self.conjunction(w, prop, sure, rest, &mut |fx, w, equal| {
                    Ok(fx.bool_verdict(w, equal, *value, at))
                })
            }
            t::PatKind::Lit(lit) => {
                let ty = self.body_ty(pat.node, pat.ty)?;
                let value = ranges::encode(&ty, lit);
                self.conjunction(w, prop, sure, rest, &mut |fx, w, equal| match value {
                    Some(v) => fx.number_verdict(w, equal, t::PrimOp::Eq, v, (v, v), at, &ty),
                    None => Ok(None),
                })
            }
            t::PatKind::Range { lo, hi, inclusive } => {
                let ty = self.body_ty(pat.node, pat.ty)?;
                let encode = |l: &Option<t::Lit>| l.as_ref().and_then(|l| ranges::encode(&ty, l));
                let (from, to) = (encode(lo), encode(hi));
                let to = match inclusive {
                    true => to,
                    false => to.and_then(|v| v.checked_sub(1)),
                };
                let below = &mut |fx: &mut Self, w: &mut Walk<'_>, prop, sure| match hi {
                    None => rest(fx, w, prop, sure),
                    Some(_) => fx.conjunction(w, prop, sure, rest, &mut |fx, w, least| match to {
                        Some(v) => fx.number_verdict(w, least, t::PrimOp::Le, v, (0, v), at, &ty),
                        None => Ok(None),
                    }),
                };
                match lo {
                    None => below(self, w, prop, sure),
                    Some(_) => {
                        self.conjunction(w, prop, sure, below, &mut |fx, w, most| match from {
                            Some(v) => {
                                let all = (v, u128::MAX);
                                fx.number_verdict(w, most, t::PrimOp::Ge, v, all, at, &ty)
                            }
                            None => Ok(None),
                        })
                    }
                }
            }
            t::PatKind::Or(alternatives) => {
                self.alternatives(w, prop, alternatives, at, sure, rest)
            }
            t::PatKind::Variant { .. } => {
                let (At::Here { snapshot, .. }, Some((h, name, payload))) =
                    (at, self.found_variant(w, at))
                else {
                    return self.any_variant(w, prop, pat, rest);
                };
                let Some((arm, parts)) = self.arm_prop(prop, pat, &name, &payload)? else {
                    return Ok(None);
                };
                let verdict = match parts {
                    Some(parts) => self.each_matches(w, arm, &parts, sure, rest)?,
                    None => Some((false, self.itself(arm))),
                };
                let Some((holds, proof)) = verdict else {
                    return Ok(None);
                };
                // `prop` and its proof at the variant, along the proof that the
                // value is the variant
                let Some((states, model)) = split_last(self.st, prop) else {
                    return Ok(None);
                };
                let View::Model { r, .. } = self.st.tm_view(model) else {
                    return Ok(None);
                };
                let c::TmTree::ShapeTy { s: shape } = self.tys.snapshot_type(pat.node, pat.ty)?
                else {
                    return Ok(None);
                };
                let shape = c::tree::shape_id(self.st, &shape);
                let payload: Vec<c::Tm> = (0..payload.len())
                    .map(|i| mk::var(self.st, &format!("{h}.{i}")))
                    .collect();
                let is = Along::new(
                    mk::shape_ty(self.st, shape),
                    self.id(snapshot),
                    mk::variant(self.st, shape, &name, &payload),
                    mk::var(self.st, &h),
                );
                // under the binders of the value and of its equation
                let value = mk::bound(self.st, 1);
                let model = self.st.tm(View::Model { t: value, r });
                let mut states = mk::app(self.st, states, model);
                if !holds {
                    states = not(self.st, states);
                }
                Ok(Some((holds, is.transport(self.st, states, proof))))
            }
            t::PatKind::Struct { .. } => {
                let At::Here { place, snapshot } = at else {
                    return self.any_variant(w, prop, pat, rest);
                };
                let (_, adt, _) = self.tys.adt_at(pat.node, pat.ty)?;
                let [(name, declared)] = &adt.ctors[..] else {
                    return Ok(None);
                };
                let field = |f: &String| At::Here {
                    place: c::Place::Field {
                        p: Box::new(place.clone()),
                        f: f.clone(),
                    },
                    snapshot: c::TmTree::Field {
                        t: Arc::new(snapshot.clone()),
                        f: f.clone(),
                    },
                };
                let fields: Vec<At> = declared.iter().map(|(f, _)| field(f)).collect();
                let name = name.clone();
                match self.arm_prop(prop, pat, &name, &fields)? {
                    Some((arm, Some(parts))) => self.each_matches(w, arm, &parts, sure, rest),
                    _ => Ok(None),
                }
            }
            t::PatKind::Tuple(_) | t::PatKind::Slice { .. } | t::PatKind::Proof { .. } => Ok(None),
        }
    }

    /// [`Self::matches`] of each of `fields` in order.
    fn each_matches(
        &mut self,
        w: &mut Walk<'_>,
        prop: c::Tm,
        fields: &[FieldAt<'_>],
        sure: bool,
        rest: &mut Rest<'b, '_>,
    ) -> R<Verdict> {
        match fields {
            [] => rest(self, w, prop, sure),
            [(None, _), more @ ..] => self.each_matches(w, prop, more, sure, rest),
            [(Some(pat), at), more @ ..] => {
                self.matches(w, prop, pat, at, sure, &mut |fx, w, prop, sure| {
                    fx.each_matches(w, prop, more, sure, rest)
                })
            }
        }
    }

    /// `a && b`, for `a` a comparison and `b` that `rest` matches.
    fn conjunction(
        &mut self,
        w: &mut Walk<'_>,
        prop: c::Tm,
        sure: bool,
        rest: &mut Rest<'b, '_>,
        first: &mut dyn FnMut(&mut Self, &Walk<'_>, c::Tm) -> R<Verdict>,
    ) -> R<Verdict> {
        let Some([a, b]) = args_of(self.st, prop, "And") else {
            return Ok(None);
        };
        let first = first(self, w, a)?;
        let by_operand = |fx: &mut Self, side: &str, never: c::Tm| {
            let whole = mk::bound(fx.st, 0);
            let operand = lemma(fx.st, side, &[a, b, whole]);
            let never = mk::app(fx.st, never, operand);
            Some((false, mk::lam(fx.st, prop, never)))
        };
        if let Some((false, never)) = first {
            return Ok(by_operand(self, "And.left", never));
        }
        Ok(match (first, rest(self, w, b, sure && first.is_some())?) {
            (_, Some((false, never))) => by_operand(self, "And.right", never),
            (Some((_, p)), Some((_, q))) => {
                Some((true, lemma(self.st, "And.intro", &[a, b, p, q])))
            }
            _ => None,
        })
    }

    /// Whether the value matches one of the patterns, by the first it does.
    fn alternatives(
        &mut self,
        w: &mut Walk<'_>,
        prop: c::Tm,
        pats: &[t::Pat],
        at: &At,
        sure: bool,
        rest: &mut Rest<'b, '_>,
    ) -> R<Verdict> {
        let [pat, more @ ..] = pats else {
            return Ok(None);
        };
        if more.is_empty() {
            return self.matches(w, prop, pat, at, sure, rest);
        }
        let Some([a, b]) = args_of(self.st, prop, "Or") else {
            return Ok(None);
        };
        let first = self.matches(w, a, pat, at, sure, rest)?;
        if let Some((true, p)) = first {
            return Ok(Some((true, lemma(self.st, "Or.inl", &[a, b, p]))));
        }
        let others = self.alternatives(w, b, more, at, sure, rest)?;
        Ok(match (first, others) {
            (_, Some((true, q))) => Some((true, lemma(self.st, "Or.inr", &[a, b, q]))),
            (Some((_, p)), Some((_, q))) => {
                let never = mk::c(self.st, "False", &[]);
                let whole = mk::bound(self.st, 0);
                let never = lemma(self.st, "Or.elim", &[a, b, never, whole, p, q]);
                Some((false, mk::lam(self.st, prop, never)))
            }
            _ => None,
        })
    }

    /// [`Self::matches`] of a struct or enum that the path did not take apart:
    /// it does not match where no variant does, whatever its fields are, since
    /// `rest` does not.
    fn any_variant(
        &mut self,
        w: &mut Walk<'_>,
        prop: c::Tm,
        pat: &t::Pat,
        rest: &mut Rest<'b, '_>,
    ) -> R<Verdict> {
        let (path, adt, _) = self.tys.adt_at(pat.node, pat.ty)?;
        let of = adt.params.len();
        let Some(rec) = adt.eliminator(adt.for_cases(), path, 0) else {
            return Ok(None);
        };
        // whether each case has a hypothesis for a field of the same type
        let hypotheses = adt.for_cases().hypotheses();
        let variants = adt.ctors.iter().map(|(name, fields)| (name, fields.len()));
        let variants: Vec<(String, usize)> = variants.map(|(v, n)| (v.clone(), n)).collect();
        let (Some((states, value)), Some((_, _, args))) =
            (split_last(self.st, prop), term::spine(self.st, prop))
        else {
            return Ok(None);
        };
        // the parameters, the motive, the arms and the value
        let Some(View::Lam { domain: whole, .. }) = args.get(of).map(|m| self.st.tm_view(*m))
        else {
            return Ok(None);
        };
        let mut never = vec![];
        for (i, (variant, arity)) in variants.iter().enumerate() {
            let names: Vec<String> = (0..*arity).map(|_| self.fresh("part")).collect();
            let vars: Vec<c::Tm> = names.iter().map(|x| mk::var(self.st, x)).collect();
            let fields: Vec<At> = vars.iter().map(|x| At::Within(*x)).collect();
            let Some((arm, parts)) = self.arm_prop(prop, pat, variant, &fields)? else {
                return Ok(None);
            };
            let mut proof = match parts {
                None => self.itself(arm),
                Some(parts) => match self.each_matches(w, arm, &parts, false, rest)? {
                    Some((false, proof)) => proof,
                    _ => return Ok(None),
                },
            };
            // a function of the fields, and of what the recursion gives for
            // each field of the same type
            let mut arm = args[of + 1 + i];
            let mut domains = vec![];
            for x in &vars {
                let View::Lam { domain, body } = self.st.tm_view(arm) else {
                    return Ok(None);
                };
                domains.push(domain);
                arm = c::terms::instantiate(self.st, body, *x);
            }
            for (x, _) in vars
                .iter()
                .zip(&domains)
                .rev()
                .filter(|(_, d)| hypotheses && **d == whole)
            {
                let field = mk::app(self.st, states, *x);
                let field = not(self.st, field);
                proof = mk::lam(self.st, field, proof);
            }
            for (x, domain) in names.iter().zip(domains).rev() {
                let x = self.st.sym(x);
                let body = c::terms::bind_names(self.st, proof, &[(x, 0)], 0);
                proof = mk::lam(self.st, domain, body);
            }
            never.push(proof);
        }
        let any = mk::bound(self.st, 0);
        let any = mk::app(self.st, states, any);
        let any = not(self.st, any);
        let motive = mk::lam(self.st, whole, any);
        let rec = c::tree::id(self.st, &rec);
        let args = args[..of].iter().copied().chain([motive]);
        let args: Vec<c::Tm> = args.chain(never).chain([value]).collect();
        Ok(Some((false, mk::apps(self.st, rec, args))))
    }

    /// The proof that `prop`, which is `False`, does not hold.
    fn itself(&mut self, prop: c::Tm) -> c::Tm {
        let whole = mk::bound(self.st, 0);
        mk::lam(self.st, prop, whole)
    }

    /// The proposition that the `match` `prop` of the logic, on a value of
    /// `pat`'s type, gives for the constructor `name` with `fields`, and the
    /// pattern for each of those; no patterns where `pat` is another
    /// constructor's, and the proposition `False`.
    #[allow(clippy::type_complexity)]
    fn arm_prop<'a>(
        &mut self,
        prop: c::Tm,
        pat: &'a t::Pat,
        name: &str,
        fields: &'a [At],
    ) -> R<Option<(c::Tm, Option<Vec<FieldAt<'a>>>)>> {
        let (_, adt, _) = self.tys.adt_at(pat.node, pat.ty)?;
        let Some(ctor) = adt.ctors.iter().position(|(v, _)| v == name) else {
            return Ok(None);
        };
        let pats: Option<Vec<Option<&t::Pat>>> = match &pat.kind {
            t::PatKind::Variant { variant, fields } if variant == name => {
                Some(fields.iter().map(Some).collect())
            }
            t::PatKind::Struct { fields, .. } => {
                let written = |f: &String| fields.iter().find(|(g, _)| g == f).map(|(_, p)| p);
                let declared = adt.ctors[ctor].1.iter();
                Some(declared.map(|(f, _)| written(f)).collect())
            }
            _ => None,
        };
        let arity = adt.ctors[ctor].1.len();
        if arity != fields.len() || pats.as_ref().is_some_and(|p| p.len() != arity) {
            return Ok(None);
        }
        // the parameters, the motive, the arms and the value
        let arm = adt.params.len() + 1 + ctor;
        let args = term::spine(self.st, prop).map(|(_, _, args)| args);
        let Some(mut arm) = args.and_then(|args| args.get(arm).copied()) else {
            return Ok(None);
        };
        let parts: Option<Vec<FieldAt<'a>>> = pats.map(|p| p.into_iter().zip(fields).collect());
        for i in 0..arity {
            let model = match parts.as_ref().map(|parts| parts[i]) {
                Some((_, At::Within(model))) => *model,
                Some((Some(p), At::Here { snapshot, .. })) => {
                    let model = self.tys.model_of(p.node, p.ty, snapshot.clone())?;
                    self.id(&model)
                }
                // the arm does not name a field without a pattern
                _ => mk::c(self.st, "True", &[]),
            };
            arm = mk::app(self.st, arm, model);
            arm = beta_head(self.st, arm);
        }
        // nor what the recursion gives for a field of the same type
        while let View::Lam { body, .. } = self.st.tm_view(arm) {
            let unused = mk::c(self.st, "True", &[]);
            arm = c::terms::instantiate(self.st, body, unused);
        }
        Ok(Some((arm, parts)))
    }

    /// The variant that the path found the value `at` to be: the proof of it,
    /// its name and its payload.
    fn found_variant(&self, w: &Walk<'_>, at: &At) -> Option<(String, String, Vec<At>)> {
        let At::Here { place: at, .. } = at else {
            return None;
        };
        self.found[w.matched.outer..].iter().find_map(|f| match f {
            Found::Variant {
                place,
                h,
                variant,
                payload,
            } if place == at => {
                let payload = payload.iter().enumerate().map(|(i, place)| At::Here {
                    place: place.clone(),
                    snapshot: c::TmTree::Var {
                        x: format!("{h}.{i}"),
                    },
                });
                Some((h.clone(), variant.clone(), payload.collect()))
            }
            _ => None,
        })
    }

    /// Whether the `bool` `at` is `value`, which `equal` states.
    fn bool_verdict(&mut self, w: &Walk<'_>, equal: c::Tm, value: bool, at: &At) -> Verdict {
        let (h, is, _) = self.found_variant(w, at)?;
        let h = mk::var(self.st, &h);
        if (is == "true") == value {
            return Some((true, h));
        }
        let [_, b, _] = term::eq_parts(self.st, equal)?;
        let differs = match value {
            true => "Bool.eq_false.ne",
            false => "Bool.eq_true.ne",
        };
        Some((false, lemma(self.st, differs, &[b, h])))
    }

    /// Whether the number `at` compares with `value` by `op`, which `prop`
    /// states: whether it is in the interval `within`.
    #[allow(clippy::too_many_arguments)]
    fn number_verdict(
        &mut self,
        w: &Walk<'_>,
        prop: c::Tm,
        op: t::PrimOp,
        value: u128,
        within: (u128, u128),
        at: &At,
        ty: &c::Ty,
    ) -> R<Verdict> {
        let At::Here { place: at, .. } = at else {
            return Ok(None);
        };
        let mut known = Values::of(ty);
        for f in &self.found[w.matched.outer..] {
            let Found::Number {
                place,
                op: by,
                value: with,
                holds,
                h,
                known: now,
            } = f
            else {
                continue;
            };
            if place != at {
                continue;
            }
            if (*by, *with) == (op, value) {
                let (holds, h) = (*holds, h.clone());
                let h = mk::var(self.st, &h);
                let proof = tested(self.st, prop, holds, h);
                return Ok(proof.map(|proof| (holds, proof)));
            }
            known = Some(now.clone());
        }
        let Some(known) = known else {
            return Ok(None);
        };
        let (lo, hi) = within;
        let holds = known.inside(lo, hi);
        if !holds && !known.within(lo, hi).is_empty() {
            return Ok(None);
        }
        Ok(Some((holds, self.search_for(prop, holds)?)))
    }

    /// Whether the guard holds, which `prop` states of the parts of the value
    /// it names. A path comes to a guard once for each way in which the value
    /// matches the pattern, in the pattern's order.
    fn guard_verdict(&mut self, w: &mut Walk<'_>, prop: c::Tm, sure: bool) -> R<Verdict> {
        if is_const(self.st, prop, "True") {
            return Ok(Some((true, mk::c(self.st, "True.intro", &[]))));
        }
        if !sure {
            return Ok(None);
        }
        let of = w.matched;
        let mut guards = self.found[of.outer..].iter().filter_map(|f| match f {
            Found::Guard {
                arm,
                holds,
                proof,
                bound,
            } if *arm == of.arm => Some((*holds, *proof, bound)),
            _ => None,
        });
        let Some((holds, proof, bound)) = guards.nth(w.guards) else {
            return Ok(None);
        };
        w.guards += 1;
        let Some(proof) = proof else {
            return Ok(Some((holds, self.search_for(prop, holds)?)));
        };
        // each binding by the part of the value that it names
        let names = bound.iter().filter_map(|(x, name)| {
            let (_, part) = w.bound.iter().rev().find(|(y, _)| x == y)?;
            Some((name.as_str(), part))
        });
        let names: Vec<_> = names.collect();
        if names.is_empty() {
            return Ok(Some((holds, proof)));
        }
        let proof = c::tree::tree(self.st, proof);
        let proof = map_now(&proof, &mut |_, x| {
            let (_, part) = names.iter().find(|(name, _)| *name == x)?;
            Some((*part).clone())
        });
        Ok(Some((holds, self.id(&proof))))
    }
}
