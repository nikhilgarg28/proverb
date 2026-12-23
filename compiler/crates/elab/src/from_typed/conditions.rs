//! The conditions of run-time code: every `if`, `while`, link of a `let`
//! chain and match guard puts what its condition came to in scope here, and
//! nowhere else (`logic.facts.flow`).
//!
//! `if a && b { T } else { E }` is elaborated as the tests that decide it,
//! `a` and then `b`, and not as a case on the `bool` they come to, which
//! would keep no fact of either. `T`, which one path reaches, stands on that
//! path and knows `a` and `b`. `E`, which a path reaches from each test, is a
//! join point, so that its code is written once; each path to it passes the
//! proof of what the whole condition came to there, `!(a && b)`. `a || b` is
//! the same with the branches exchanged. Of a single test, one path reaches
//! each branch.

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
fn compound(e: &t::Expr) -> bool {
    match parts(e) {
        Some(Parts::Not(a)) => compound(a),
        Some(Parts::Pair { .. }) => true,
        None => false,
    }
}

/// The value a condition has on one path only, every test of it having gone
/// one way: `true` for `a && b`, `false` for `a || b`, and either for a single
/// test.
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
    /// A single test and the proposition it states, written out; its value,
    /// where that is made already ([`Body::first_test`]).
    Test(&'e t::Expr, Option<TmTree>, Option<c::Operand>),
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
        let Form::Test(_, Some(states), _) = &self.form else {
            return None;
        };
        let proof = tested(states, value, tr::var(h))?;
        Some(tr::id(st, &proof))
    }
}

/// That the single test which states `states` came to `value`, by `h`, that
/// its `bool` did.
fn tested(states: &TmTree, value: bool, h: TmTree) -> Option<TmTree> {
    // `x != y` states `!(x === y)`, and its `bool` is `!` of the one of `x == y`
    let (compared, negated) = match search::negation(states) {
        Some(equal) => (equal, true),
        None => (states, false),
    };
    let Some((decider, x, y)) = search::decider(compared) else {
        let [_, b, _] = search::equation_of(states)?;
        return Some(match value {
            true => h,
            false => tr::apps(tr::c("Bool.eq_false.ne", &[]), [b.clone(), h]),
        });
    };
    let of = |lemma: &str, h: TmTree| {
        let lemma = tr::c(&format!("{decider}.{lemma}"), &[]);
        tr::apps(lemma, [x.clone(), y.clone(), h])
    };
    if !negated {
        return Some(of(if value { "sound" } else { "refute" }, h));
    }
    let equal = tr::apps(tr::c(decider, &[]), [x.clone(), y.clone()]);
    let h = tr::apps(tr::c(&format!("Bool.not.{value}"), &[]), [equal, h]);
    Some(match value {
        true => of("refute", h),
        // `!(x != y)` is `!!(x === y)`
        false => tr::lam(states.clone(), tr::app(tr::bound(0), of("sound", h))),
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

/// A condition to branch on, its first test's value made.
struct Asked<'e> {
    node: t::NodeId,
    cond: Condition<'e>,
    /// The value it has where its tests' own path goes on.
    on: bool,
    /// Proves in each branch what the condition came to there.
    name: Option<t::LocalId>,
    /// The branch for the other value is written on each path that reaches
    /// it, and not once at a join point.
    in_place: bool,
    /// What that branch knows at a join point, besides what `name` proves.
    knows: Knows,
}

/// What the branch at the join point of a condition's paths knows of it.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Knows {
    /// What the condition came to, and what every path to it knows.
    Outcome,
    Nothing,
}

/// The tests of a condition, with the branch that is not theirs to go on as.
struct Decided<T> {
    tests: Tests,
    /// That branch, where it is written once for several paths.
    shared: Option<Shared>,
    /// What each writing of it gave.
    outs: Vec<T>,
}

/// The branch of a compound condition that more than one path reaches.
struct Shared {
    j: String,
    listed: Vec<(String, String)>,
    params: Vec<(String, c::LogicalTy)>,
    /// What is saved for the kept bindings before its code, and where that
    /// starts.
    saved: Vec<(t::NodeId, Frame)>,
    start: Standing,
    path: Seg,
}

impl Shared {
    /// Its statement, which goes before the tests that jump to it, and what
    /// it writes.
    fn frame(self) -> (Frame, BTreeSet<String>) {
        let (arm, written) = self.path.arm();
        let mut code = self.saved;
        code.extend(arm.frames);
        let frame = Frame::Shared {
            j: self.j,
            listed: self.listed,
            params: self.params,
            body: close(code, arm.tail),
        };
        (frame, written)
    }
}

impl Body<'_> {
    /// The condition `e`, with what it states where a proof of that is
    /// `wanted`.
    fn condition<'e>(&mut self, e: &'e t::Expr, wanted: bool) -> Condition<'e> {
        let Some(parts) = parts(e) else {
            let states = if wanted { self.states(e) } else { None };
            return Condition {
                states: states.as_ref().map(|p| self.id(p)),
                form: Form::Test(e, states, None),
            };
        };
        match parts {
            Parts::Not(a) => {
                let a = self.condition(a, wanted);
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
                let a = self.condition(first, wanted || name.is_some());
                let b = self.condition(second, wanted);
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

    /// Make the value of a single test before its paths part, so that what it
    /// needs is made and ended once.
    fn first_test(&mut self, cond: &mut Condition<'_>) -> R<()> {
        match &mut cond.form {
            Form::Test(e, _, value) => {
                *value = Some(self.operand(e)?);
                Ok(())
            }
            Form::Not(a) => self.first_test(a),
            Form::Pair { .. } => Ok(()),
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
            _ if place(e) => self.read_logic(|tys, s| tys.model(e, s)).ok()?.0,
            _ => return None,
        };
        Some((sort, model))
    }

    /// Go on along the current path where `cond` comes to `on`; each path on
    /// which it does not runs `other`, which ends it. Gives the proof that
    /// `cond` came to `on`, where `cond` states a proposition, and `other` the
    /// proof that it did not, where that is `refuted`: `other` has a use for it.
    fn test(
        &mut self,
        cond: &Condition<'_>,
        on: bool,
        refuted: bool,
        other: &mut dyn FnMut(&mut Self, Option<c::Tm>) -> R<()>,
    ) -> R<Option<c::Tm>> {
        let (and, first, name, second) = match &cond.form {
            Form::Test(e, _, value) => {
                let o = match value {
                    Some(o) => o.clone(),
                    None => self.operand(e)?,
                };
                if self.ended() {
                    return Ok(None);
                }
                let h = self.fresh("h");
                let exit = self.path(|fx| {
                    let proof = match refuted {
                        true => cond.by_test(fx.st, !on, &h),
                        false => None,
                    };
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
                let p = self.test(a, !on, refuted, &mut |fx, p| {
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
                Some(failed) if refuted && first.often_not(on) => {
                    let carried = Some(Carried::Came(failed));
                    let params = self.carry(carried.as_ref());
                    let (p, failed) =
                        self.gather(first, on, carried, params, false, &mut first_fails)?;
                    self.push_shared(failed.shared);
                    self.go_on(failed.tests);
                    p
                }
                _ => self.test(first, on, refuted, &mut first_fails)?,
            };
            if self.ended() {
                return Ok(None);
            }
            if let Some((h, at)) = name {
                self.named_fact_by(h, at, on, p)?;
            }
            let q = self.test(second, on, refuted, &mut |fx, q| {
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
                let p = fx.test(first, !on, carried.is_some(), &mut |fx, p| {
                    enter(fx, true, p)
                })?;
                if fx.ended() {
                    return Ok(());
                }
                if let Some((h, at)) = name {
                    fx.named_fact_by(h, at, !on, p)?;
                }
                let q = fx.test(second, on, refuted, &mut |fx, q| {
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

    /// `x = e` for a compound condition `e`, after which `x` is known to be
    /// true exactly when what `e` states holds. Whether it did: not where `e`
    /// states nothing, or reads `x`.
    pub(super) fn compound_value(&mut self, e: &t::Expr, x: &str) -> R<bool> {
        if !compound(e) || self.result_temp.as_deref() == Some(x) {
            return Ok(false);
        }
        let cond = self.condition(e, true);
        let Some(p) = cond.states else {
            return Ok(false);
        };
        let states = tr::tree(self.st, p);
        let mut nows = vec![];
        collect_now(&states, &mut nows);
        if nows.iter().any(|(_, y)| y == x) {
            return Ok(false);
        }
        self.next_id += 1;
        let now = TmTree::Now {
            id: self.next_id - 1,
            x: x.to_string(),
        };
        let truth = tr::c("Bool.true", &[]);
        let holds = tr::eq(tr::bool_ty(), now, truth.clone());
        let to = tr::pi(holds.clone(), states.clone());
        let from = tr::pi(states.clone(), holds.clone());
        let came = tr::apps(tr::c("And", &[]), [to.clone(), from.clone()]);
        let carried = Some(Carried::Named(came));
        let on = one_way(e);
        let j = self.fresh("j");
        let scope = self.seg.flow.scope.clone();
        let (path, entries) = self.with_drops(&j, &scope, |fx| {
            let mut entries = vec![];
            let mut set = |fx: &mut Self, value: bool, p: Option<c::Tm>| {
                let name = if value { "true" } else { "false" };
                fx.write(
                    c::Place::Loc { x: x.to_string() },
                    c::RVal::Use {
                        o: c::Operand::Const {
                            c: c::Const::Bool { value },
                        },
                    },
                );
                let holds = fx.renumber_now(&holds, &mut BTreeMap::new());
                let to = tr::pi(holds.clone(), states.clone());
                let from = tr::pi(states.clone(), holds.clone());
                let proof = p.map(|p| {
                    let value_is = tr::c(&format!("Bool.{name}"), &[]);
                    let (ty, v) = (tr::id(fx.st, &tr::bool_ty()), tr::id(fx.st, &value_is));
                    let same = c::kernel::refl(fx.st, ty, v);
                    let same = tr::tree(fx.st, same);
                    let p = tr::tree(fx.st, p);
                    let (f, g) = if value {
                        (tr::lam(holds.clone(), p), tr::lam(states.clone(), same))
                    } else {
                        let ne = tr::apps(tr::c("Bool.eq_false.ne", &[]), [value_is, same]);
                        let never = |goal: &TmTree, no: TmTree| {
                            tr::apps(
                                tr::c("False.elim", &[0]),
                                [goal.clone(), tr::app(no, tr::bound(0))],
                            )
                        };
                        (
                            tr::lam(holds.clone(), never(&states, ne)),
                            tr::lam(states.clone(), never(&holds, p)),
                        )
                    };
                    let whole = tr::apps(tr::c("And.intro", &[]), [to.clone(), from.clone(), f, g]);
                    tr::id(fx.st, &whole)
                });
                fx.enter_join(&j, scope.len(), carried.as_ref(), proof, &mut entries)
            };
            let path = fx.path_w(|fx| {
                let p = fx.test(&cond, on, true, &mut |fx, p| set(fx, !on, p))?;
                set(fx, on, p)
            })?;
            Ok((path, entries))
        })?;
        let (rest, written) = path;
        self.seg.written.extend(written.iter().cloned());
        let params = self.carry(carried.as_ref());
        self.join_with(j, &scope, &entries, &written, params, rest)?;
        Ok(true)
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

    /// Ask whether `e` holds, to go on where it comes to `on`: its first
    /// test's value is made here, which may end the path. `small` is whether
    /// the branch for the other value is little enough code to write on every
    /// path that reaches it, where it knows each test of that path.
    fn ask<'e>(
        &mut self,
        e: &'e t::Expr,
        on: bool,
        name: Option<t::LocalId>,
        small: bool,
        knows: Knows,
    ) -> R<Asked<'e>> {
        let in_place = !compound(e) || (small && name.is_none());
        let mut cond = self.condition(e, name.is_some() || compound(e));
        self.first_test(&mut cond)?;
        Ok(Asked {
            node: e.node,
            cond,
            on,
            name,
            in_place,
            knows,
        })
    }

    /// The tests of a condition, a path that goes on where it comes to its
    /// `on`. `other` writes the branch for the other value, and ends it.
    fn decide<T>(
        &mut self,
        asked: &Asked<'_>,
        other: &mut dyn FnMut(&mut Self) -> R<T>,
    ) -> R<Decided<T>> {
        let &Asked { node, on, name, .. } = asked;
        if asked.in_place {
            let mut outs = vec![];
            let ((), tests) = self.aside(|fx| {
                let proof = fx.test(&asked.cond, on, name.is_some(), &mut |fx, p| {
                    if let Some(h) = name {
                        fx.named_fact_by(h, node, !on, p)?;
                    }
                    outs.push(other(fx)?);
                    Ok(())
                })?;
                match name {
                    Some(h) if !fx.ended() => fx.named_fact_by(h, node, on, proof),
                    _ => Ok(()),
                }
            })?;
            return Ok(Decided {
                tests,
                shared: None,
                outs,
            });
        }
        let (mut cond, mut to) = (&asked.cond, on);
        let carried = match (cond.outcome(self.st, !on), name) {
            (Some(p), Some(_)) => Some(Carried::Came(p)),
            (None, Some(h)) => Some(Carried::Named(self.named_prop(h, node, !on)?)),
            (_, None) if asked.knows == Knows::Nothing => None,
            (_, None) => {
                // `!c` is false where `c` is true, which says more than `!!c`
                while let Form::Not(c) = &cond.form {
                    (cond, to) = (c, !to);
                }
                cond.outcome(self.st, !to).map(Carried::Came)
            }
        };
        let params = match name {
            Some(h) => self.named_params(Some((h, !on)), node)?,
            None => self.carry(carried.as_ref()),
        };
        let common = asked.knows == Knows::Outcome;
        let (proof, mut decided) =
            self.gather(cond, to, carried, params, common, &mut |fx, _| other(fx))?;
        if let Some(h) = name
            && !decided.tests.ended()
        {
            ((), decided.tests) = self.aside(|fx| {
                fx.go_on(decided.tests);
                fx.named_fact_by(h, node, on, proof)
            })?;
        }
        Ok(decided)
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
    ) -> R<(Option<c::Tm>, Decided<T>)> {
        let j = self.fresh("j");
        let scope = self.seg.flow.scope.clone();
        let ((proof, tests), entries) = self.with_drops(&j, &scope, |fx| {
            let mut entries = vec![];
            let tests = fx.aside(|fx| {
                fx.test(cond, on, carried.is_some(), &mut |fx, p| {
                    fx.enter_join(&j, scope.len(), carried.as_ref(), p, &mut entries)
                })
            })?;
            Ok((tests, entries))
        })?;
        if entries.is_empty() {
            let decided = Decided {
                tests,
                shared: None,
                outs: vec![],
            };
            return Ok((proof, decided));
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
        };
        let decided = Decided {
            tests,
            shared: Some(shared),
            outs: vec![out],
        };
        Ok((proof, decided))
    }

    /// `if e { then } else { els }`.
    pub(super) fn if_test(
        &mut self,
        e: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        let never = |ty: t::TyId| *self.tys.d.ty(ty) == t::Ty::Never;
        let then_ends = never(then.ty);
        let else_ends = els.is_some_and(|e| never(e.ty));
        // Go on as the branch that finishes, for the code after the `if`.
        let on = match compound(e) {
            true => one_way(e),
            false => else_ends && !then_ends,
        };
        // Where the branch written at several places is the only one that
        // finishes, it is written once, and the code after stands in it. A
        // form that gives the body's result has no code after it.
        let is_result = matches!(&dest, Dest::Place(c::Place::Loc { x }, _)
            if self.result_temp.as_ref() == Some(x));
        let outcome_follows = !is_result && if on { then_ends } else { else_ends };
        let small = !outcome_follows
            && match on {
                true => els.is_none_or(plain_expr),
                false => plain_block(then),
            };
        let asked = self.ask(e, on, name, small, Knows::Outcome)?;
        if self.ended() {
            return Ok(());
        }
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
        let ((decided, single), arrivals) = self.with_drops(&j, &scope, |fx| {
            let mut decided = fx.decide(&asked, &mut |fx| branch(fx, !on, scope.len()))?;
            let mut arrivals: Vec<Flow> = decided.outs.drain(..).flatten().collect();
            let end = &decided.tests.end;
            // Where the other branch does not finish, the code after the `if`
            // stands inside this one, where its tests still hold.
            let depth = match arrivals.is_empty() {
                true => end.flow.scope.len(),
                false => scope.len(),
            };
            let single = match decided.tests.ended() {
                true => None,
                false => Some(fx.on_path(end.flow.clone(), |fx| {
                    fx.stand(end);
                    branch(fx, on, depth)
                })?),
            };
            arrivals.extend(single.iter().filter_map(|(ends, _)| ends.clone()));
            Ok(((decided, single), arrivals))
        })?;
        let Decided { tests, shared, .. } = decided;
        let (single_ends, single) = match single {
            Some((ends, path)) => (ends.is_some(), Some(path.arm())),
            None => (false, None),
        };
        match (shared, arrivals.as_slice()) {
            // the code after the `if` stands in the shared branch
            (Some(shared), [arrival]) if !single_ends => {
                self.seg.written.extend(tests.path.written);
                let tail = match single {
                    Some((arm, writes)) => {
                        self.seg.written.extend(writes);
                        arm.close()
                    }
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
            // it stands in the one branch that finishes, or nowhere
            (shared, arrivals) if arrivals.len() <= usize::from(single_ends) => {
                self.push_shared(shared);
                self.go_on(tests);
                let Some((arm, writes)) = single else {
                    return Ok(());
                };
                self.seg.written.extend(writes.iter().cloned());
                match arrivals {
                    [arrival] => self.only_branch(j, arm, arrival, &writes),
                    _ => {
                        self.seg.tail = Some(arm.close());
                        Ok(())
                    }
                }
            }
            (shared, arrivals) => {
                let mut path = tests.path;
                if let Some((frame, writes)) = shared.map(Shared::frame) {
                    path.frames.insert(0, (self.at, frame));
                    path.written.extend(writes);
                }
                if let Some((arm, writes)) = single {
                    path.tail = Some(arm.close());
                    path.written.extend(writes);
                }
                let (arm, written) = path.arm();
                self.seg.written.extend(written.iter().cloned());
                self.join(j, &scope, arrivals, &written, arm.close())
            }
        }
    }

    /// The tests of the condition `e`, then what `branch` writes for each
    /// value of it, which ends the path. `name` proves in each what `e` came
    /// to. `when_not` is what else `branch` knows of a compound `e` where that
    /// is false.
    pub(super) fn branches(
        &mut self,
        e: &t::Expr,
        name: Option<t::LocalId>,
        when_not: Knows,
        branch: &mut dyn FnMut(&mut Self, bool) -> R<()>,
    ) -> R<()> {
        // the branch at the join point is the one that may know nothing
        let on = compound(e) && (when_not == Knows::Nothing || one_way(e));
        let asked = self.ask(e, on, name, false, when_not)?;
        if self.ended() {
            return Ok(());
        }
        let decided = self.decide(&asked, &mut |fx| branch(fx, !on))?;
        self.push_shared(decided.shared);
        self.go_on(decided.tests);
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
        let cond = self.condition(e, name.is_some() || compound(e));
        let proof = self.test(&cond, true, false, &mut |fx, _| fail(fx))?;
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
    fn push_shared(&mut self, shared: Option<Shared>) {
        if let Some(shared) = shared {
            let (frame, written) = shared.frame();
            self.seg.written.extend(written);
            self.push(frame);
        }
    }
}
