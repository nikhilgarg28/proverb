//! What `PartialEquiv`, `Equiv` and `ExactEquiv` derived on an enum or on
//! its model give (`gen.derive.model.relations`): the relation and the
//! proofs of its laws, as Core terms.
//!
//! The derive writes them as a program too, which says how the fields are
//! compared and by what laws. A proof from that program would take every
//! pair of variants. These terms compare the variants' numbers first, as
//! those of `DecidableEq` do, so each is linear in the variants.

use super::{Answer, Compare, Definition, Field, Shape, along, is, lam, names, pi, sort, to};
use crate::from_typed::trees::bool_const;
use crate::from_typed::{R, Types, unsupported};
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, bool_ty, c, eq, int_lit, var};
use proverb_typed as t;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Law {
    Refl,
    Symm,
    Trans,
    /// `ExactEquiv::exact`: `a == b` makes `a === b`.
    Exact,
}

/// What the numbers of a numbered enum's `eq` are, in the derive's
/// `compare`: that two values have one number just where they are related.
pub(super) struct Numbered {
    /// The enum's `number`, from its values to `Int`.
    pub(super) number: Tm,
    /// `compare`'s name.
    pub(super) name: String,
}

/// By what each field of each constructor meets a law: its type's own law,
/// or `None` for a field of the type itself, by induction.
pub(super) type ByLaws = Vec<Vec<Option<Tm>>>;

impl Law {
    pub(super) fn named(member: &str) -> Option<Law> {
        Some(match member {
            "refl" => Law::Refl,
            "symm" => Law::Symm,
            "trans" => Law::Trans,
            "exact" => Law::Exact,
            _ => return None,
        })
    }

    /// How many values it is about.
    fn sides(self) -> usize {
        match self {
            Law::Refl => 1,
            Law::Symm | Law::Exact => 2,
            Law::Trans => 3,
        }
    }
}

/// From `h`, a proof of `((p0 && p1) && ..)`, one of each.
fn split(props: &[Tm], h: Tm) -> Option<Vec<Tm>> {
    if props.is_empty() {
        return Some(vec![]);
    }
    let mut out = vec![];
    let mut rest = h;
    for k in (1..props.len()).rev() {
        let at = [whole(&props[..k]), props[k].clone(), rest];
        out.push(apps(c("And.right", &[]), at.clone()));
        rest = apps(c("And.left", &[]), at);
    }
    out.push(rest);
    out.reverse();
    Some(out)
}

/// `((p0 && p1) && ..)`.
fn whole(props: &[Tm]) -> Tm {
    (props.iter().cloned())
        .reduce(|p, q| Answer::Prop.both(p, q))
        .unwrap_or_else(|| Answer::Prop.yes())
}

/// A proof of `((p0 && p1) && ..)` from one of each.
fn join(props: &[Tm], proofs: Vec<Tm>) -> Tm {
    let proofs = proofs.into_iter().enumerate();
    // `true === true`, of a variant without fields
    let yes = || apps(c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
    proofs
        .reduce(|(_, before), (k, h)| {
            let at = [whole(&props[..k]), props[k].clone(), before, h];
            (k, apps(c("And.intro", &[]), at))
        })
        .map_or_else(yes, |(_, proof)| proof)
}

impl Shape {
    fn relation(&self, a: Tm, b: Tm) -> Tm {
        apps(self.compared(""), [a, b])
    }

    /// What the relation says of the fields of two values with one
    /// constructor, called as [`Shape::test`] has it.
    fn relations(&self, fields: &[Field], (x, y): (&str, &str)) -> Vec<Tm> {
        let pairs = names(x, fields).into_iter().zip(names(y, fields));
        let own = self.compared("");
        (fields.iter().zip(pairs))
            .map(|(f, (x, y))| f.by.decide(&own, x, y))
            .collect()
    }

    /// The proof of a law of the relation of this shape, called `name`, and
    /// the definitions it uses. Each case of `a` takes the other values
    /// apart by [`Shape::against`], so all have its constructor, and is then
    /// a law of each field.
    pub(super) fn law(&self, law: Law, name: &str, by: &ByLaws) -> Option<(Vec<Definition>, Tm)> {
        let ty = self.whole();
        let (a, b, c) = (var("$a"), var("$b"), var("$c"));
        let relation = |a: &Tm, b: &Tm| self.relation(a.clone(), b.clone());
        // `fun b => ..` and `Π b. ..` over the values
        let over = |x: &str, body: Tm| lam(x, ty.clone(), body);
        let every = |x: &str, body: Tm| pi(x, ty.clone(), body);
        // the law of field `k` at its own arguments, or at those that the
        // hypothesis of the field takes
        let of_field = |i: usize, k: usize, own: Vec<Tm>, induction: Vec<Tm>| match &by[i][k] {
            Some(law) => apps(law.clone(), own),
            None => apps(var(&format!("$ih{k}")), induction),
        };
        let proof = match law {
            Law::Refl => {
                let claim = |a: Tm| Some(relation(&a, &a));
                let value = self.recursor(0, &claim, a, &|i, fs| {
                    let proofs = (names("x", fs).into_iter().enumerate())
                        .map(|(k, x)| of_field(i, k, vec![x], vec![]))
                        .collect();
                    Some(join(&self.relations(fs, ("x", "x")), proofs))
                })?;
                return Some((vec![], over("$a", value)?));
            }
            Law::Symm => {
                let turned = |a: &Tm| over("$b", relation(&b, a));
                let claim = |a: Tm| every("$b", to(relation(&a, &b), relation(&b, &a))?);
                self.recursor(0, &claim, a.clone(), &|i, fs| {
                    let known = split(&self.relations(fs, ("x", "y")), var("$e"))?;
                    let values = names("x", fs).into_iter().zip(names("y", fs)).zip(known);
                    let proofs = (values.enumerate())
                        .map(|(k, ((x, y), e))| {
                            of_field(i, k, vec![x, y.clone(), e.clone()], vec![y, e])
                        })
                        .collect();
                    let proof = join(&self.relations(fs, ("y", "x")), proofs);
                    let at = self.ctor(i, &names("x", fs));
                    self.against(name, i, ("x", "y"), "$e", turned(&at)?, proof)
                })?
            }
            Law::Trans => {
                let step = |a: &Tm| every("$c", to(relation(&b, &c), relation(a, &c))?);
                let claim = |a: Tm| every("$b", to(relation(&a, &b), step(&a)?)?);
                self.recursor(0, &claim, a.clone(), &|i, fs| {
                    let one = split(&self.relations(fs, ("x", "y")), var("$e"))?;
                    let two = split(&self.relations(fs, ("y", "z")), var("$f1"))?;
                    let values = names("x", fs).into_iter().zip(names("y", fs));
                    let values = values.zip(names("z", fs)).zip(one.into_iter().zip(two));
                    let proofs = (values.enumerate())
                        .map(|(k, (((x, y), z), (e, f)))| {
                            let induction = vec![y.clone(), e.clone(), z.clone(), f.clone()];
                            of_field(i, k, vec![x, y, z, e, f], induction)
                        })
                        .collect();
                    let proof = join(&self.relations(fs, ("x", "z")), proofs);
                    let at = self.ctor(i, &names("x", fs));
                    let last = over("$c", relation(&at, &c))?;
                    let proof = self.against(name, i, ("y", "z"), "$f1", last, proof)?;
                    self.against(name, i, ("x", "y"), "$e", over("$b", step(&at)?)?, proof)
                })?
            }
            Law::Exact => {
                let same = |a: &Tm| eq(ty.clone(), a.clone(), b.clone());
                let claim = |a: Tm| every("$b", to(relation(&a, &b), same(&a))?);
                self.recursor(0, &claim, a.clone(), &|i, fs| {
                    let known = split(&self.relations(fs, ("x", "y")), var("$e"))?;
                    let values = names("x", fs).into_iter().zip(names("y", fs)).zip(known);
                    let equal = (values.enumerate())
                        .map(|(k, ((x, y), e))| {
                            of_field(i, k, vec![x, y.clone(), e.clone()], vec![y, e])
                        })
                        .collect();
                    let proof = self.equal(i, equal)?;
                    let at = self.ctor(i, &names("x", fs));
                    self.against(name, i, ("x", "y"), "$e", over("$b", same(&at))?, proof)
                })?
            }
        };
        // the law takes the values first, then what it assumes of them
        let proof = match law {
            Law::Trans => {
                let (h1, h2) = (relation(&a, &b), relation(&b, &c));
                let proof = apps(proof, [b, var("$h1"), c, var("$h2")]);
                let proof = lam("$h1", h1, lam("$h2", h2, proof)?)?;
                over("$c", proof)?
            }
            _ => app(proof, b),
        };
        let value = over("$a", over("$b", proof)?)?;
        Some((self.taking_apart(name)?.into(), value))
    }
}

impl Shape {
    /// The derive's `compare`: `number(a) === number(b)`, decided, is
    /// `a == b`. Each constructor without fields has a number of its own,
    /// from 0. Those with fields share the next, and the law is not about an
    /// `a` that has it.
    ///
    /// One half is by [`Shape::against`]. The other reads the constructor
    /// from the number: `same n M` is `M` of the constructor numbered `n`.
    pub(super) fn numbered(&self, by: &Numbered) -> Option<(Vec<Definition>, Tm)> {
        let ty = self.whole();
        let int = || c("Int", &[]);
        let (a, b) = (var("$a"), var("$b"));
        let number = |x: &Tm| app(by.number.clone(), x.clone());
        let units: Vec<usize> = (0..self.ctors.len())
            .filter(|&i| self.ctors[i].1.is_empty())
            .collect();
        let mixed = units.len() < self.ctors.len();
        let after = int_lit(units.len() as i128);

        let same = format!("{}.same", by.name);
        let family = to(ty.clone(), sort(0))?;
        let mut leaves: Vec<Tm> = (units.iter())
            .map(|&i| app(var("$M"), self.ctor(i, &[])))
            .collect();
        if mixed {
            leaves.push(c("True", &[]));
        }
        let mut parts: Vec<Definition> = self.taking_apart(&by.name)?.into();
        parts.push(self.define(
            same.clone(),
            to(c("Nat", &[]), to(family, sort(0))?)?,
            self.choose(0, &leaves, 0)?,
        )?);

        // that the constructor numbered `z` is related to `b`
        let related = |z: Tm, b: &Tm| {
            let to_b = lam("$x", ty.clone(), self.relation(var("$x"), b.clone()))?;
            let at = apps(self.at(&same), [var("$n"), to_b]);
            let of_nat = lam("$n", c("Nat", &[]), at)?;
            let negative = lam("$n", c("Nat", &[]), c("True", &[]))?;
            let motive = lam("$z", int(), sort(0))?;
            Some(apps(c("Int.rec", &[1]), [motive, of_nat, negative, z]))
        };
        let refl = || apps(c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
        let known = self.recursor(0, &|b| related(number(&b), &b), b.clone(), &|_, fs| {
            Some(match fs {
                [] => refl(),
                _ => c("True.intro", &[]),
            })
        })?;

        let equal = |x: &Tm, y: Tm| is(apps(c("Int.beq", &[]), [x.clone(), y]), true);
        let halves = |a: &Tm, n: &Tm| {
            let (p, q) = (equal(n, number(&b)), self.relation(a.clone(), b.clone()));
            Some((to(p.clone(), q.clone())?, to(q, p)?))
        };
        // over `b`, and for an enum with fields over `i`, that it is not the
        // number after, and that it is `a`'s
        let over = |a: &Tm, body: Tm, bind: fn(&str, Tm, Tm) -> Option<Tm>| {
            let body = if mixed {
                let shared = eq(int(), var("$i"), after.clone());
                let own = eq(int(), var("$i"), number(a));
                let body = bind("$hi", own, body)?;
                let body = bind("$own", to(shared, c("False", &[]))?, body)?;
                bind("$i", int(), body)?
            } else {
                body
            };
            bind("$b", ty.clone(), body)
        };
        let claim = |a: Tm| {
            let (forward, back) = halves(&a, &number(&a))?;
            over(&a, apps(c("And", &[]), [forward, back]), pi)
        };
        let value = self.recursor(0, &claim, a.clone(), &|i, fs| {
            let at = self.ctor(i, &names("x", fs));
            if !fs.is_empty() {
                let (forward, back) = halves(&at, &number(&at))?;
                let goal = apps(c("And", &[]), [forward, back]);
                let absurd = app(var("$own"), var("$hi"));
                return over(&at, apps(c("False.elim", &[0]), [goal, absurd]), lam);
            }
            let own = int_lit(units.iter().position(|&u| u == i)? as i128);
            let (forward, back) = halves(&at, &own)?;
            let (p, q) = (
                equal(&own, number(&b)),
                self.relation(at.clone(), b.clone()),
            );
            let ends = apps(
                c("Int.beq.sound", &[]),
                [own.clone(), number(&b), var("$e")],
            );
            let read = along(
                0,
                &int(),
                own.clone(),
                number(&b),
                ends,
                to(related(var("$end"), &b)?, q.clone())?,
                lam("$q", q, var("$q"))?,
            )?;
            let there = lam("$e", p.clone(), app(read, known.clone()))?;
            let p = lam("$b", ty.clone(), p)?;
            let back_ = self.against(&by.name, i, ("x", "y"), "$e", p, refl())?;
            let proof = apps(
                c("And.intro", &[]),
                [forward, back, there, app(back_, b.clone())],
            );
            over(&at, proof, lam)
        })?;
        Some((parts, lam("$a", ty.clone(), value)?))
    }
}

/// The comparisons of the fields, one for each constructor, in the program
/// of a relation or of `same`: an enum's is a `match` in each arm of a
/// `match`.
pub(super) fn of_variants(body: &t::Block) -> Option<Vec<&t::Expr>> {
    let t::ExprKind::Match { arms, .. } = &body.tail.as_ref()?.kind else {
        return None;
    };
    let same = arms.iter().map(|arm| inner(&arm.body, 1));
    same.collect()
}

/// The body of the first arm of each of the next `depth` matches: the one
/// for the same variant.
fn inner(mut e: &t::Expr, mut depth: usize) -> Option<&t::Expr> {
    loop {
        match &e.kind {
            t::ExprKind::Match { arms, .. } if depth > 0 => {
                e = &arms.first()?.body;
                depth -= 1;
            }
            t::ExprKind::Block(b) if depth > 0 && b.stmts.is_empty() => e = b.tail.as_ref()?,
            _ => return (depth == 0).then_some(e),
        }
    }
}

/// The function that `number` is in `decide!(unfold!(number(a)) === ..)`.
fn called(mut e: &t::Expr) -> Option<&t::Callee> {
    loop {
        e = match &e.kind {
            t::ExprKind::Decide(p) => p,
            t::ExprKind::LogicOp { args, .. } => args.first()?,
            t::ExprKind::Unfold { call } => call,
            t::ExprKind::Call { callee, .. } => return Some(callee),
            _ => return None,
        }
    }
}

impl Types<'_> {
    /// The proof of a law of a relation that a derive writes, over
    /// `binders`; `None` where the relation is the program's own, as a
    /// struct's is, which has no pairs of variants.
    pub(super) fn derived_law(
        &self,
        f: &t::FnDecl,
        law: Law,
        r#impl: &str,
        binders: &[(String, Tm)],
    ) -> R<Option<(Vec<Definition>, Tm)>> {
        let Some(shape) = self.law_shape(f, law, r#impl, binders)? else {
            return Ok(None);
        };
        let by = self.field_laws(f, law, &shape)?;
        let name = self.d.path_of(self.d.path);
        match by.and_then(|by| shape.law(law, name, &by)) {
            Some(proof) => Ok(Some(proof)),
            None => unsupported(self.d.node, "a derived law of this form"),
        }
    }

    /// The derive's `compare` ([`Shape::numbered`]); `None` as for
    /// [`Types::derived_law`].
    pub(super) fn derived_numbers(
        &self,
        f: &t::FnDecl,
        binders: &[(String, Tm)],
    ) -> R<Option<(Vec<Definition>, Tm)>> {
        let form = || unsupported(self.d.node, "a derived comparison of numbers of this form");
        let t::Ty::Proof(p) = self.d.ty(f.ret) else {
            return form();
        };
        let t::ExprKind::LogicOp {
            op: t::LogicOp::Iff,
            args,
        } = &self.d.term(*p).kind
        else {
            return form();
        };
        let [numbers, related] = &args[..] else {
            return form();
        };
        let (Some(number), t::ExprKind::Call { callee, .. }) = (called(numbers), &related.kind)
        else {
            return form();
        };
        let relation = self.member_head(self.d.node, callee)?;
        let Some(shape) = self.shape_of(relation.as_ref(), binders)? else {
            return Ok(None);
        };
        let name = self.d.path_of(self.d.path);
        let path = self.d.path_of(number.item);
        let at = self.generic_args(self.d.node, path, number, None)?;
        let numbered = Numbered {
            number: apps(c(path, &[]), at),
            name: name.into(),
        };
        match shape.numbered(&numbered) {
            Some(proof) => Ok(Some(proof)),
            None => form(),
        }
    }

    /// The shape of the relation that the law `f` is about, at `binders`.
    fn law_shape(
        &self,
        f: &t::FnDecl,
        law: Law,
        r#impl: &str,
        binders: &[(String, Tm)],
    ) -> R<Option<Shape>> {
        // the relation of `Refl` and `Exact` is another implementation's:
        // the one in what the law proves or assumes
        let of = match law {
            Law::Symm | Law::Trans => return self.shape_named(&format!("{impl}::equiv")),
            Law::Refl => Some(f.ret),
            Law::Exact => f.params.get(2).map(|h| h.ty),
        };
        let relation = match of.map(|ty| self.d.ty(ty)) {
            Some(t::Ty::Proof(p)) => match &self.d.term(*p).kind {
                t::ExprKind::Call { callee, .. } => self.member_head(self.d.node, callee)?,
                _ => None,
            },
            _ => None,
        };
        self.shape_of(relation.as_ref(), binders)
    }

    /// The shape of the derived relation `name`: an error where it is not
    /// lowered yet, as its laws are then lowered again after it.
    fn shape_named(&self, name: &str) -> R<Option<Shape>> {
        match self.definition(name) {
            Some(d) => Ok(d.derived.as_ref().and_then(|d| d.shape.clone())),
            None => unsupported(self.d.node, "a derived law before its relation"),
        }
    }

    /// The shape of `relation`, a derived one at some arguments, for a
    /// definition over `binders`.
    fn shape_of(&self, relation: Option<&Tm>, binders: &[(String, Tm)]) -> R<Option<Shape>> {
        let Some((name, _, args)) = relation.and_then(crate::from_typed::trees::spine) else {
            return unsupported(self.d.node, "a derived law of this form");
        };
        let Some(mut shape) = self.shape_named(name)? else {
            return Ok(None);
        };
        // at that implementation's arguments
        let args: Vec<Tm> = args.into_iter().cloned().collect();
        let names = shape.binders.iter().map(|(x, _)| x.clone());
        let at: Vec<(String, Tm)> = names.zip(args.clone()).collect();
        for a in &mut shape.args {
            *a = a.subst(&at);
        }
        for field in shape.ctors.iter_mut().flat_map(|(_, fields)| fields) {
            field.ty = field.ty.subst(&at);
            if let Compare::Related(relation) = &mut field.by {
                *relation = relation.subst(&at);
            }
        }
        shape.compares.1 = args;
        shape.binders = binders.to_vec();
        Ok(Some(shape))
    }

    /// The law of each field that the program of `f` names, in
    /// `let _e0 = T::symm(a0, b0, _);`.
    fn field_laws(&self, f: &t::FnDecl, law: Law, shape: &Shape) -> R<Option<ByLaws>> {
        let tail = f.body.as_ref().and_then(|b| b.tail.as_ref());
        let Some(t::ExprKind::Match { arms, .. }) = tail.map(|e| &e.kind) else {
            return Ok(None);
        };
        let member = self.d.path_of(self.d.path).rsplit("::").next();
        let mut out = vec![];
        for (arm, (_, fields)) in arms.iter().zip(&shape.ctors) {
            let Some(same) = inner(&arm.body, law.sides() - 1) else {
                return Ok(None);
            };
            let stmts = match &same.kind {
                t::ExprKind::Block(b) => &b.stmts[..],
                _ => &[],
            };
            let mut by = vec![];
            for s in stmts {
                if let t::Stmt::Let { init: Some(e), .. } = s
                    && let t::ExprKind::Call { callee, .. } = &e.kind
                    && self.d.path_of(callee.item).rsplit("::").next() == member
                {
                    by.push(self.member_head(e.node, callee)?);
                }
            }
            let own = |(f, by): (&Field, &Option<Tm>)| (f.by == Compare::Itself) == by.is_none();
            if by.len() != fields.len() || !fields.iter().zip(&by).all(own) {
                return Ok(None);
            }
            out.push(by);
        }
        Ok((out.len() == shape.ctors.len()).then_some(out))
    }

    /// The logical member of an implementation that `callee` is, before its
    /// arguments; `None` for the one being defined.
    pub(super) fn member_head(&self, node: t::NodeId, callee: &t::Callee) -> R<Option<Tm>> {
        let path = self.d.path_of(callee.item);
        let Some(member) = self.env.members.get(path) else {
            return unsupported(node, "a derived relation by no trait");
        };
        if self.own_member(self.d.path_of(self.d.path), member, callee) {
            return Ok(None);
        }
        let Some(interface) = self.env.interfaces.get(&member.r#trait) else {
            return unsupported(node, "a derived relation by no trait");
        };
        let (head, _) = self.member_at(node, member, interface, callee, None)?;
        Ok(Some(head))
    }
}
