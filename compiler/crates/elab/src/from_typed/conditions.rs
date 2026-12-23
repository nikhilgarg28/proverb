//! Conditions made of `&&`, `||` and `!` (`logic.facts.flow`).
//!
//! `if a && b { T } else { E }` is elaborated as the tests that decide it,
//! `a` and then `b`, and not as a case on the `bool` they come to, which
//! would keep no fact of either. `T`, which one path reaches, stands on that
//! path and knows `a` and `b`. `E`, which a path reaches from each test, is a
//! join point, so that its code is written once; each path to it passes the
//! proof of what the whole condition came to there, `!(a && b)`. `a || b` is
//! the same with the branches exchanged.

use super::logic::Sort;
use super::*;
use proverb_core::chapter13::TmTree;
use proverb_core::chapter13::terms::mk;
use proverb_core::chapter13::tree as tr;

/// The operands of a condition's outermost `!`, or its outermost `&&` or
/// `||`.
enum Parts<'e> {
    Not(&'e t::Expr),
    Pair {
        and: bool,
        first: &'e t::Expr,
        /// `(h: a) && b`: `h` proves in `b` what `a` came to
        /// (`logic.facts.flow.named`).
        name: Option<t::LocalId>,
        second: &'e t::Expr,
    },
}

/// `e` taken apart; none for a single test. The typed tree writes `a && b`
/// as `if a { b } else { false }` and `a || b` as `if a { true } else { b }`.
fn parts(e: &t::Expr) -> Option<Parts<'_>> {
    let literal = |e: &t::Expr| match &e.kind {
        t::ExprKind::Lit(t::Lit::Bool(v)) => Some(*v),
        _ => None,
    };
    match &e.kind {
        t::ExprKind::Prim {
            op: t::PrimOp::Not,
            args,
            ..
        } => match &args[..] {
            [a] => Some(Parts::Not(a)),
            _ => None,
        },
        t::ExprKind::If {
            cond,
            then,
            els: Some(els),
            name,
        } if then.stmts.is_empty() => {
            let tail = then.tail.as_deref()?;
            let (and, second) = if literal(els) == Some(false) {
                (true, tail)
            } else if literal(tail) == Some(true) {
                (false, &**els)
            } else {
                return None;
            };
            Some(Parts::Pair {
                and,
                first: cond,
                name: *name,
                second,
            })
        }
        _ => None,
    }
}

/// Whether more than one test decides `e`.
pub(super) fn compound(e: &t::Expr) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => compound(a),
        Some(Parts::Pair { .. }) => true,
        None => false,
    }
}

/// The value a compound condition has on one path only, every test of it
/// having gone one way: `true` for `a && b`, `false` for `a || b`.
fn one_way(e: &t::Expr) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => !one_way(a),
        Some(Parts::Pair { and, .. }) => and,
        None => true,
    }
}

/// A condition with what it states. The propositions and proofs of a long
/// condition repeat those of its parts, which the store holds once.
struct Condition<'e> {
    /// The proposition, as a name of the condition proves it
    /// (`ops.match.named`); none when the condition reads a value that is
    /// not a place, such as a call's.
    states: Option<c::Tm>,
    form: Form<'e>,
}

enum Form<'e> {
    /// A single test and the proposition it states.
    Test(&'e t::Expr, Option<c::Tm>),
    Not(Box<Condition<'e>>),
    Pair {
        and: bool,
        first: Box<Condition<'e>>,
        name: Option<(t::LocalId, t::NodeId)>,
        second: Box<Condition<'e>>,
    },
}

impl Condition<'_> {
    /// The proposition that it came to `value`.
    fn outcome(&self, st: &mut Store, value: bool) -> Option<c::Tm> {
        let p = self.states?;
        Some(if value { p } else { not(st, p) })
    }

    /// Whether it can fail to come to `on` in more than one way, each a path
    /// of its own.
    fn often_not(&self, on: bool) -> bool {
        match &self.form {
            Form::Test(..) => false,
            Form::Not(a) => a.often_not(!on),
            Form::Pair { and, second, .. } => *and == on || second.often_not(on),
        }
    }

    /// Of a pair, its connective and what its operands state.
    fn stated_pair(&self) -> Option<(bool, c::Tm, c::Tm)> {
        match &self.form {
            Form::Pair {
                and, first, second, ..
            } => Some((*and, first.states?, second.states?)),
            _ => None,
        }
    }

    /// `a && b` is false, or `a || b` true, by `p`, the same of one operand.
    fn by_one(&self, st: &mut Store, is_first: bool, p: c::Tm) -> Option<c::Tm> {
        let (and, a, b) = self.stated_pair()?;
        Some(if and {
            let side = if is_first { "And.left" } else { "And.right" };
            let pair = pair(st, "And", a, b);
            let whole = mk::bound(st, 0);
            let operand = lemma(st, side, &[a, b, whole]);
            let never = mk::app(st, p, operand);
            mk::lam(st, pair, never)
        } else {
            let side = if is_first { "Or.inl" } else { "Or.inr" };
            lemma(st, side, &[a, b, p])
        })
    }

    /// `a && b` is true, or `a || b` false, by the same of both operands.
    fn by_both(&self, st: &mut Store, p: c::Tm, q: c::Tm) -> Option<c::Tm> {
        let (and, a, b) = self.stated_pair()?;
        Some(if and {
            lemma(st, "And.intro", &[a, b, p, q])
        } else {
            let either = pair(st, "Or", a, b);
            let never = mk::c(st, "False", &[]);
            let whole = mk::bound(st, 0);
            let never = lemma(st, "Or.elim", &[a, b, never, whole, p, q]);
            mk::lam(st, either, never)
        })
    }

    /// That `!a` came to `value`, by `p`, that `a` came to the other.
    fn by_negated(&self, st: &mut Store, value: bool, p: c::Tm) -> Option<c::Tm> {
        let Form::Not(a) = &self.form else {
            return None;
        };
        if value {
            return Some(p);
        }
        let denied = not(st, a.states?);
        let whole = mk::bound(st, 0);
        let never = mk::app(st, whole, p);
        Some(mk::lam(st, denied, never))
    }

    /// That a single test came to `value`, by `h`, the fact that its `bool`
    /// did, which its branch gives.
    fn by_test(&self, st: &mut Store, value: bool, h: &str) -> Option<c::Tm> {
        let Form::Test(_, Some(states)) = &self.form else {
            return None;
        };
        let h = mk::var(st, h);
        tested(st, *states, value, h)
    }
}

/// That the single test which states `states` came to `value`, by `h`, that
/// its `bool` did.
fn tested(st: &mut Store, states: c::Tm, value: bool, h: c::Tm) -> Option<c::Tm> {
    // `x != y` states `!(x === y)`, and its `bool` is `!` of the one of `x == y`
    let (compared, negated) = match term::pi(st, states) {
        Some((equal, never)) if term::is_const(st, never, "False") => (equal, true),
        _ => (states, false),
    };
    let Some((decider, x, y)) = search::decider(st, compared) else {
        let [_, b, _] = term::eq_parts(st, states)?;
        return Some(match value {
            true => h,
            false => lemma(st, "Bool.eq_false.ne", &[b, h]),
        });
    };
    let of =
        |st: &mut Store, name: &str, h: c::Tm| lemma(st, &format!("{decider}.{name}"), &[x, y, h]);
    if !negated {
        return Some(of(st, if value { "sound" } else { "refute" }, h));
    }
    let equal = lemma(st, decider, &[x, y]);
    let h = lemma(st, &format!("Bool.not.{value}"), &[equal, h]);
    Some(match value {
        true => of(st, "refute", h),
        // `!(x != y)` is `!!(x === y)`
        false => {
            let whole = mk::bound(st, 0);
            let equal = of(st, "sound", h);
            let never = mk::app(st, whole, equal);
            mk::lam(st, states, never)
        }
    })
}

fn lemma(st: &mut Store, name: &str, args: &[c::Tm]) -> c::Tm {
    let lemma = mk::c(st, name, &[]);
    mk::apps(st, lemma, args.iter().copied())
}

/// `a && b` or `a || b`, as `connective`.
fn pair(st: &mut Store, connective: &str, a: c::Tm, b: c::Tm) -> c::Tm {
    lemma(st, connective, &[a, b])
}

fn not(st: &mut Store, p: c::Tm) -> c::Tm {
    let never = mk::c(st, "False", &[]);
    mk::pi(st, p, never)
}

/// What the paths to a join point prove of the condition they tested.
enum Carried {
    /// A condition's [`Condition::outcome`]. It reads places that no test of
    /// it writes, so it is the same term on every path.
    Came(c::Tm),
    /// What a name proves of a condition that states no proposition, read
    /// again on each path, where the places it reads may differ.
    Named(TmTree),
}

/// Where a path has got to, for one that goes on from there.
struct Standing {
    flow: Flow,
    /// The current name of each kept binding (`logic.kept`).
    proofs: Vec<(t::LocalId, String)>,
    /// The scoped facts it has over those of the path it left.
    facts: Vec<(String, usize)>,
}

/// The tests of a condition, a path of their own that the current one goes
/// on as ([`Body::go_on`]).
struct Tests {
    path: Seg,
    end: Standing,
}

impl Tests {
    fn ended(&self) -> bool {
        self.path.tail.is_some()
    }
}

/// The branch of a compound condition that more than one path reaches.
struct Shared<T> {
    j: String,
    listed: Vec<(String, String)>,
    params: Vec<(String, c::LogicalTy)>,
    /// What is saved for the kept bindings before its code, and where that
    /// starts.
    saved: Vec<(t::NodeId, Frame)>,
    start: Standing,
    /// Its code, and what elaborating it gave.
    path: Seg,
    out: T,
}

impl Body<'_> {
    fn condition<'e>(&mut self, e: &'e t::Expr) -> Condition<'e> {
        let Some(parts) = parts(e) else {
            let states = self.states(e).map(|p| self.id(&p));
            return Condition {
                states,
                form: Form::Test(e, states),
            };
        };
        match parts {
            Parts::Not(a) => {
                let a = self.condition(a);
                Condition {
                    states: a.states.map(|a| not(self.st, a)),
                    form: Form::Not(Box::new(a)),
                }
            }
            Parts::Pair {
                and,
                first,
                name,
                second,
            } => {
                let name = name.map(|h| (h, first.node));
                let (a, b) = (self.condition(first), self.condition(second));
                let connective = if and { "And" } else { "Or" };
                let states = a.states.zip(b.states);
                Condition {
                    states: states.map(|(a, b)| pair(self.st, connective, a, b)),
                    form: Form::Pair {
                        and,
                        first: Box::new(a),
                        name,
                        second: Box::new(b),
                    },
                }
            }
        }
    }

    /// The proposition a single test states: a comparison of numbers read
    /// from places, or a `bool` place. Reading it runs nothing, so it says
    /// the same wherever those places keep their values.
    fn states(&mut self, e: &t::Expr) -> Option<TmTree> {
        use t::PrimOp as P;
        if let t::ExprKind::Prim { op, args, .. } = &e.kind {
            let (P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge, [a, b]) = (op, &args[..]) else {
                return None;
            };
            let (sort, a) = self.number(a)?;
            let (other, b) = self.number(b)?;
            return (sort == other).then(|| logic::compared(*op, sort, a, b))?;
        }
        let (sort, b) = self.number(e)?;
        (sort == Sort::Bool).then(|| tr::eq(tr::bool_ty(), b, tr::c("Bool.true", &[])))
    }

    /// The model of a literal, or of a local or a field of one.
    fn number(&mut self, e: &t::Expr) -> Option<(Sort, TmTree)> {
        fn place(e: &t::Expr) -> bool {
            match &e.kind {
                t::ExprKind::Local(_) => true,
                t::ExprKind::Use { place: p, .. } | t::ExprKind::Field { base: p, .. } => place(p),
                _ => false,
            }
        }
        let sort = self.tys.model_sort(e.node, e.ty).ok()?;
        if !matches!(sort, Sort::Nat | Sort::Int | Sort::Bool) {
            return None;
        }
        let model = match &e.kind {
            t::ExprKind::Lit(l) => self.tys.lit_at(e.node, e.ty, l).ok()?,
            _ if place(e) => self.read_logic(None, |tys, s| tys.model(e, s)).ok()?.0,
            _ => return None,
        };
        Some((sort, model))
    }

    /// Go on along the current path where `cond` comes to `on`; each path on
    /// which it does not runs `other`, which ends it. Gives the proof that
    /// `cond` came to `on`, and `other` the proof that it did not, where
    /// `cond` states a proposition.
    fn test(
        &mut self,
        cond: &Condition<'_>,
        on: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<()>,
    ) -> R<Option<c::Tm>> {
        let (and, first, name, second) = match &cond.form {
            Form::Test(e, _) => {
                let o = self.operand(e)?;
                if self.ended() {
                    return Ok(None);
                }
                let h = self.fresh("h");
                let exit = self.path(|fx| {
                    let proof = cond.by_test(fx.st, !on, &h);
                    other(fx, proof)
                })?;
                let holds = cond.by_test(self.st, on, &h);
                let at = mem::replace(&mut self.at, e.node);
                self.push(Frame::Guard {
                    o,
                    h,
                    continues_on_true: on,
                    exit,
                });
                self.at = at;
                return Ok(holds);
            }
            Form::Not(a) => {
                let p = self.test(a, !on, &mut |fx, p| {
                    let proof = p.and_then(|p| cond.by_negated(fx.st, !on, p));
                    other(fx, proof)
                })?;
                return Ok(p.and_then(|p| cond.by_negated(self.st, on, p)));
            }
            Form::Pair {
                and,
                first,
                name,
                second,
            } => (*and, first, *name, second),
        };
        if and == on {
            // both operands come to `on`, and either one failing decides it
            let mut first_fails = |fx: &mut Self, p: Option<c::Tm>| {
                let proof = p.and_then(|p| cond.by_one(fx.st, true, p));
                other(fx, proof)
            };
            let p = match first.outcome(self.st, !on) {
                // each of several paths would write the rest of the proof
                Some(failed) if first.often_not(on) => {
                    let carried = Some(Carried::Came(failed));
                    let params = self.carry(carried.as_ref());
                    let (p, tests, failed) =
                        self.gather(first, on, carried, params, false, &mut first_fails)?;
                    self.push_shared(failed);
                    self.go_on(tests);
                    p
                }
                _ => self.test(first, on, &mut first_fails)?,
            };
            if self.ended() {
                return Ok(None);
            }
            if let Some((h, at)) = name {
                self.named_fact_by(h, at, on, p)?;
            }
            let q = self.test(second, on, &mut |fx, q| {
                let proof = q.and_then(|q| cond.by_one(fx.st, false, q));
                other(fx, proof)
            })?;
            return Ok(p.zip(q).and_then(|(p, q)| cond.by_both(self.st, p, q)));
        }
        // either operand coming to `on` decides it: what follows is a join
        let j = self.fresh("j");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let carried = cond.outcome(self.st, on).map(Carried::Came);
        let ((rest, written), entries) = self.with_drops(&j, &base.scope, |fx| {
            let mut entries = vec![];
            let mut enter = |fx: &mut Self, first: bool, p: Option<c::Tm>| {
                let proof = p.and_then(|p| cond.by_one(fx.st, first, p));
                fx.enter_join(&j, depth, carried.as_ref(), proof, &mut entries)
            };
            let path = fx.path_w(|fx| {
                let p = fx.test(first, !on, &mut |fx, p| enter(fx, true, p))?;
                if fx.ended() {
                    return Ok(());
                }
                if let Some((h, at)) = name {
                    fx.named_fact_by(h, at, !on, p)?;
                }
                let q = fx.test(second, on, &mut |fx, q| {
                    let both = p.zip(q);
                    let proof = both.and_then(|(p, q)| cond.by_both(fx.st, p, q));
                    other(fx, proof)
                })?;
                enter(fx, false, q)
            })?;
            Ok((path, entries))
        })?;
        if entries.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(None);
        }
        let params = self.carry(carried.as_ref());
        let proof = params.first().map(|(x, _)| mk::var(self.st, x));
        self.join_with(j, &base.scope, &entries, &written, params, rest)?;
        Ok(proof)
    }

    /// The parameter by which a join point has what is carried to it.
    fn carry(&mut self, carried: Option<&Carried>) -> Vec<(String, c::LogicalTy)> {
        let Some(carried) = carried else {
            return vec![];
        };
        let r#type = self.carried(carried);
        vec![(self.fresh("came"), c::LogicalTy::Ty { r#type })]
    }

    fn carried(&mut self, carried: &Carried) -> c::Tm {
        match carried {
            Carried::Came(p) => *p,
            Carried::Named(p) => {
                let here = self.renumber_now(p, &mut BTreeMap::new());
                self.id(&here)
            }
        }
    }

    /// Jump to the join point `j`, made where `depth` locals were in scope,
    /// with the proposition it carries, by `proof` or what the search finds.
    fn enter_join(
        &mut self,
        j: &str,
        depth: usize,
        carried: Option<&Carried>,
        proof: Option<c::Tm>,
        entries: &mut Vec<Flow>,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        // the proof is made where the tests' facts and the places it reads
        // still stand, before the path ends what it declared
        let mut args = vec![];
        if let Some(prop) = carried {
            let prop = self.carried(prop);
            let proof = proof.unwrap_or_else(|| {
                self.next_id += 1;
                mk::hole(self.st, self.next_id - 1)
            });
            let x = self.fresh("came");
            self.let_known(x.clone(), prop, proof);
            args.push(c::LArg::Term {
                t: mk::var(self.st, &x),
            });
        }
        self.drop_doomed(j)?;
        self.end_to(depth)?;
        entries.push(self.seg.flow.clone());
        let jump = self.jump_with(j.to_string(), args);
        self.end_with(jump, vec![]);
        Ok(())
    }

    /// The tests of the compound condition `e`, a path that goes on where `e`
    /// comes to `on`, the value it has on one path only ([`one_way`]). The
    /// branch for the other value is what `other` writes, at a join point:
    /// none where no path reaches it. `name` proves in each branch what `e`
    /// came to there.
    fn decide<T>(
        &mut self,
        e: &t::Expr,
        on: bool,
        name: Option<t::LocalId>,
        other: &mut dyn FnMut(&mut Self) -> R<T>,
    ) -> R<(Tests, Option<Shared<T>>)> {
        let (mut cond, mut to) = (self.condition(e), on);
        let carried = match (cond.outcome(self.st, !on), name) {
            (Some(p), Some(_)) => Some(Carried::Came(p)),
            (None, Some(h)) => Some(Carried::Named(self.named_prop(h, e.node, !on)?)),
            (_, None) => {
                // `!c` is false where `c` is true, which says more than `!!c`
                while let Form::Not(c) = cond.form {
                    (cond, to) = (*c, !to);
                }
                cond.outcome(self.st, !to).map(Carried::Came)
            }
        };
        let params = match name {
            Some(h) => self.named_params(Some((h, !on)), e.node)?,
            None => self.carry(carried.as_ref()),
        };
        let (proof, mut tests, shared) =
            self.gather(&cond, to, carried, params, true, &mut |fx, _| other(fx))?;
        if let Some(h) = name
            && !tests.ended()
        {
            ((), tests) = self.aside(|fx| {
                fx.go_on(tests);
                fx.named_fact_by(h, e.node, on, proof)
            })?;
        }
        Ok((tests, shared))
    }

    /// [`Self::test`] on a path of its own, where the paths on which `cond`
    /// does not come to `on` meet at a join point with `params`, what is
    /// `carried` there, and with `common` the facts they all know. `other`
    /// writes its code, given the proof it has; nothing where no path does.
    fn gather<T>(
        &mut self,
        cond: &Condition<'_>,
        on: bool,
        carried: Option<Carried>,
        mut params: Vec<(String, c::LogicalTy)>,
        common: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<T>,
    ) -> R<(Option<c::Tm>, Tests, Option<Shared<T>>)> {
        let j = self.fresh("j");
        let scope = self.seg.flow.scope.clone();
        let ((proof, tests), entries) = self.with_drops(&j, &scope, |fx| {
            let mut entries = vec![];
            let tests = fx.aside(|fx| {
                fx.test(cond, on, &mut |fx, p| {
                    fx.enter_join(&j, scope.len(), carried.as_ref(), p, &mut entries)
                })
            })?;
            Ok((tests, entries))
        })?;
        if entries.is_empty() {
            return Ok((proof, tests, None));
        }
        let (flow, listed) = self.merge(&scope, &entries, &tests.path.written)?;
        let came = params.first().map(|(x, _)| mk::var(self.st, x));
        let known = self.scoped_facts.len();
        let ((saved, start, out), path) = self.on_path(flow, |fx| {
            let proved = fx.join_kept(&j, &mut params)?;
            if common {
                fx.keep_common(&mut params);
            }
            for h in proved {
                fx.save_reads(h)?;
            }
            let saved = mem::take(&mut fx.seg.frames);
            let start = fx.standing(known);
            Ok((saved, start, other(fx, came)?))
        })?;
        let shared = Shared {
            j,
            listed,
            params,
            saved,
            start,
            path,
            out,
        };
        Ok((proof, tests, Some(shared)))
    }

    /// Whether the code after `if e { then } else { els }` knows what the
    /// compound condition `e` came to (`logic.facts.flow`): the branch one
    /// path reaches does not finish, so the other one always ran. A form that
    /// gives the body's result has no code after it.
    pub(super) fn outcome_follows(
        &self,
        e: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        dest: &Dest,
    ) -> bool {
        let branch = if one_way(e) {
            Some(then.ty)
        } else {
            els.map(|e| e.ty)
        };
        let is_result = matches!(dest, Dest::Place(c::Place::Loc { x }, _)
            if self.result_temp.as_ref() == Some(x));
        !is_result && branch.is_some_and(|ty| *self.tys.d.ty(ty) == t::Ty::Never)
    }

    /// `if e { then } else { els }` with a compound condition.
    pub(super) fn if_compound(
        &mut self,
        e: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        let on = one_way(e);
        let j = self.fresh("j");
        self.result_join(&j, &dest);
        let scope = self.seg.flow.scope.clone();
        // a branch, on a path of its own that began with `depth` locals
        let branch = |fx: &mut Self, value: bool, depth: usize| {
            match els {
                _ if value => fx.block(then, dest.clone())?,
                Some(e) => fx.expr_into(e, dest.clone())?,
                None => fx.unit_into(dest.clone()),
            }
            fx.leave_arm(depth, Exit::Jump(j.clone()))
        };
        let ((tests, shared, single), arrivals) = self.with_drops(&j, &scope, |fx| {
            let (tests, shared) = fx.decide(e, on, name, &mut |fx| branch(fx, !on, scope.len()))?;
            let mut arrivals: Vec<Flow> = shared.iter().filter_map(|s| s.out.clone()).collect();
            // Where the shared branch does not finish, the code after the
            // `if` stands inside this one, where its tests still hold.
            let depth = match arrivals.is_empty() {
                true => tests.end.flow.scope.len(),
                false => scope.len(),
            };
            let single = match tests.ended() {
                true => None,
                false => Some(fx.on_path(tests.end.flow.clone(), |fx| {
                    fx.stand(&tests.end);
                    branch(fx, on, depth)
                })?),
            };
            arrivals.extend(single.iter().filter_map(|(ends, _)| ends.clone()));
            Ok(((tests, shared, single), arrivals))
        })?;
        let shared_ends = shared.as_ref().is_some_and(|s| s.out.is_some());
        let (single, single_writes) = match single {
            Some((_, path)) => {
                let (arm, writes) = path.arm();
                (Some(arm), writes)
            }
            None => (None, BTreeSet::new()),
        };
        self.seg.written.extend(single_writes.iter().cloned());
        match (shared, arrivals.as_slice()) {
            // the code after the `if` stands in the shared branch
            (Some(shared), [arrival]) if shared_ends => {
                self.seg.written.extend(tests.path.written);
                let tail = match single {
                    Some(arm) => arm.close(),
                    None => tests.path.tail.expect("the tests end"),
                };
                let join = Frame::Join {
                    j: shared.j,
                    listed: shared.listed,
                    params: shared.params,
                    rest: close(tests.path.frames, tail),
                };
                self.seg.frames.push((self.at, join));
                self.seg.frames.extend(shared.saved);
                self.stand(&shared.start);
                let (arm, writes) = shared.path.arm();
                self.seg.written.extend(writes.iter().cloned());
                self.only_branch(j, arm, arrival, &writes)
            }
            (shared, [_, _]) => {
                let ((), whole) = self.aside(|fx| {
                    fx.push_shared(shared);
                    fx.go_on(tests);
                    fx.seg.written.extend(single_writes);
                    fx.seg.tail = single.map(Arm::close);
                    Ok(())
                })?;
                let (arm, written) = whole.path.arm();
                self.seg.written.extend(written.iter().cloned());
                self.join(j, &scope, &arrivals, &written, arm.close())
            }
            (shared, arrivals) => {
                self.push_shared(shared);
                self.go_on(tests);
                match (single, arrivals) {
                    (Some(arm), [arrival]) => self.only_branch(j, arm, arrival, &single_writes),
                    (Some(arm), _) => {
                        self.seg.tail = Some(arm.close());
                        Ok(())
                    }
                    (None, _) => Ok(()),
                }
            }
        }
    }

    /// The tests of the compound condition `e`, then what `branch` writes
    /// for each value of it, which ends the path. `name` proves in each what
    /// `e` came to.
    pub(super) fn branches(
        &mut self,
        e: &t::Expr,
        name: Option<t::LocalId>,
        branch: &mut dyn FnMut(&mut Self, bool) -> R<()>,
    ) -> R<()> {
        let on = one_way(e);
        let (tests, shared) = self.decide(e, on, name, &mut |fx| branch(fx, !on))?;
        self.push_shared(shared);
        self.go_on(tests);
        if self.ended() {
            return Ok(());
        }
        branch(self, on)
    }

    /// A link of a condition on the current path: it goes on where `e`
    /// holds, and `name` proves it there. Each path on which it fails runs
    /// `fail`, which ends it.
    pub(super) fn test_link(
        &mut self,
        e: &t::Expr,
        name: Option<t::LocalId>,
        fail: &mut dyn FnMut(&mut Self) -> R<()>,
    ) -> R<()> {
        let cond = self.condition(e);
        let proof = self.test(&cond, true, &mut |fx, _| fail(fx))?;
        match name {
            Some(h) if !self.ended() => self.named_fact_by(h, e.node, true, proof),
            _ => Ok(()),
        }
    }

    /// Run `f` on a path of its own from where the current one is, which may
    /// go on as it.
    fn aside<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Tests)> {
        let known = self.scoped_facts.len();
        let ((out, end), path) = self.on_path(self.seg.flow.clone(), |fx| {
            let out = f(fx)?;
            Ok((out, fx.standing(known)))
        })?;
        Ok((out, Tests { path, end }))
    }

    /// Where the current path is, which left another where it had `known`
    /// scoped facts.
    fn standing(&self, known: usize) -> Standing {
        Standing {
            flow: self.seg.flow.clone(),
            proofs: self.kept_now(),
            facts: self.scoped_facts[known..].to_vec(),
        }
    }

    /// Go on from `at`, which a path from here got to.
    fn stand(&mut self, at: &Standing) {
        self.seg.flow = at.flow.clone();
        for (h, x) in &at.proofs {
            self.names[h.0 as usize] = x.clone();
        }
        self.scoped_facts.extend(at.facts.iter().cloned());
    }

    /// Go on as the path of `tests`.
    fn go_on(&mut self, tests: Tests) {
        self.stand(&tests.end);
        self.seg.frames.extend(tests.path.frames);
        self.seg.written.extend(tests.path.written);
        self.seg.tail = tests.path.tail;
    }

    /// Write the code of the join point `shared`, before the tests that jump
    /// to it.
    fn push_shared<T>(&mut self, shared: Option<Shared<T>>) {
        let Some(shared) = shared else {
            return;
        };
        let (arm, written) = shared.path.arm();
        self.seg.written.extend(written);
        let mut code = shared.saved;
        code.extend(arm.frames);
        self.push(Frame::Shared {
            j: shared.j,
            listed: shared.listed,
            params: shared.params,
            body: close(code, arm.tail),
        });
    }
}
