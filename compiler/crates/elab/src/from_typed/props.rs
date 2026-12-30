//! Declared propositions (`logic.prop.decl`, RFC 0070): each is an
//! inductive family of the kernel in `Prop` (`core.decl.prop`), a proof
//! built from an arm is its constructor, and a `match` or `let` on a proof
//! is its recursor.
//!
//! Beside `R`, with arms `A`, .., elaboration defines from the kernel's
//! declaration alone:
//!
//! - `R.$cases`: a proof of `R(..)` proves whatever each arm proves from
//!   its witnesses and parts. A match on a proof is one use of it.
//!
//! and where `R` refers to itself, for lemmas that recurse on a proof
//! (`logic.fn.total.prop`):
//!
//! - `R.$with`: `R` once more, where next to each smaller proof of `R`
//!   stands what the lemma says there, `M`. A match on it gives a smaller
//!   proof and the recursive call's result together, at any depth.
//! - `R.$forget`: a proof of `R.$with` is one of `R`.
//! - `R.$induct`: `M` at every proof of `R`, from a proof of `M` that has
//!   `R.$with`: the lemma's body.
//!
//! The kernel checks each like any definition; none of them is trusted.

use super::holes::{instantiate, map_free, shift};
use super::logic::Scope;
use super::trees::{abstract_var, beta_head};
use super::{R, Types, binding, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::lower::TypeDecls;
use proverb_core::chapter13::tree as t_;
use proverb_core::proof_kernel::{Ctor, Definition, Inductive, Level};
use proverb_store::terms::Store;
use proverb_typed as t;
use std::sync::Arc;

/// Core's disjunction, which std's `Or` is the readable form of
/// (`logic.prop.or`, `core.check.bound`).
pub(super) const OR: &str = "Or";

/// A declared proposition as its uses read it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PropInfo {
    /// The kernel's name for it: its path, or `Or`.
    pub name: String,
    /// Its type parameters' variables.
    pub generics: Vec<String>,
    /// Generic positions with a level binder in the emitted family.
    level_slots: Vec<usize>,
    /// Its parameters' types, each over the type parameters' variables and
    /// the parameters before it.
    pub params: Vec<c::TmTree>,
    /// How many leading parameters every self-reference passes on
    /// unchanged; the rest are indices (`logic.prop.decl.uniform`).
    pub fixed: usize,
    /// None for one declared with `;` (`logic.prop.opaque`), and until its
    /// conditions are lowered.
    pub arms: Option<Vec<ArmInfo>>,
}

/// A way to prove a declared proposition.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ArmInfo {
    pub name: String,
    pub witnesses: usize,
    /// For each part of its condition, whether it is a self-reference.
    pub parts: Vec<bool>,
    /// `Π witnesses. Π parts. True` over the parameters. A part may leave
    /// proofs to the search.
    pub tele: c::TmTree,
}

impl PropInfo {
    pub fn recursive(&self) -> bool {
        self.arms
            .iter()
            .flatten()
            .any(|a| a.parts.iter().any(|&this| this))
    }
}

/// A declared proposition whose conditions may leave proofs to the search.
#[derive(Debug, Clone, PartialEq)]
pub struct PendingProp {
    level_params: u32,
    pub name: String,
    pub file: u32,
    pub node: t::NodeId,
    params: u32,
    ty: c::TmTree,
    ctors: Vec<(String, c::TmTree)>,
    pub holes: Vec<super::holes::Hole>,
}

impl PendingProp {
    /// Every name its declaration brings.
    pub(super) fn names(&self) -> Vec<String> {
        [self.name.clone(), format!("{}.rec", self.name)]
            .into_iter()
            .chain(self.ctors.iter().map(|(name, _)| name.clone()))
            .chain(derived_names(&self.name))
            .collect()
    }

    /// The kernel's declaration, the proofs its conditions leave found by
    /// the search from what stands before each in its arm.
    pub(super) fn filled(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        types: TypeDecls<'_>,
    ) -> R<Inductive> {
        let mut filled = self.clone();
        for (_, ty) in &mut filled.ctors {
            if ty.holes().is_empty() {
                continue;
            }
            let term = t_::id(st, ty);
            let filled = super::holes::fill(k, st, term, &[]).map_err(|e| {
                let form = "a condition whose proofs stand under this form";
                super::unfilled(e, self.file, self.node, &self.holes, form).in_file(self.file)
            })?;
            *ty = t_::tree(st, filled);
        }
        filled.inductive(st, types)
    }

    /// The constants it uses, itself apart.
    pub(super) fn uses(&self) -> std::collections::BTreeSet<&str> {
        let mut used = self.ty.constants();
        for (_, ty) in &self.ctors {
            used.extend(ty.constants());
        }
        used.remove(self.name.as_str());
        used
    }

    /// The kernel's declaration, once nothing is left to find, `types` those
    /// its conditions may name.
    pub(super) fn inductive(&self, st: &mut Store, types: TypeDecls<'_>) -> R<Inductive> {
        let mut lower = |t: &c::TmTree| {
            t_::lower_closed_at(st, types, t).or_else(|_| {
                unsupported(
                    self.node,
                    "a proposition the proof checker does not represent",
                )
            })
        };
        Ok(Inductive {
            group: vec![],
            level_params: self.level_params,
            name: self.name.clone(),
            params: self.params,
            r#type: lower(&self.ty)?,
            ctors: self
                .ctors
                .iter()
                .map(|(name, ty)| {
                    Ok(Ctor {
                        name: name.clone(),
                        r#type: lower(ty)?,
                    })
                })
                .collect::<R<_>>()?,
            after: None,
        })
    }
}

/// The names [`derived`] gives beside `R`.
pub(super) fn derived_names(name: &str) -> [String; 4] {
    ["cases", "with", "forget", "induct"].map(|d| format!("{name}.${d}"))
}

/// The other names a declaration brings: its recursor and constructors.
pub(super) fn owned(i: &Inductive) -> impl Iterator<Item = String> + '_ {
    std::iter::once(format!("{}.rec", i.name)).chain(i.ctors.iter().map(|c| c.name.clone()))
}

// ---- over an arm's parts -------------------------------------------------

/// `t`, under the last `vals.len()` binders of its context, at `vals`, each
/// a term where the result stands: `by` binders further in than `t`'s
/// context without those.
fn at(t: &c::TmTree, vals: &[c::TmTree], by: u32) -> c::TmTree {
    let n = vals.len();
    map_free(t, 0, &|j, d| {
        if (j as usize) < n {
            shift(&vals[n - 1 - j as usize], d)
        } else {
            c::TmTree::Bound {
                i: j - n as u32 + by + d,
            }
        }
    })
}

/// `t`, under `keep` binders of its own, moved under `by` more outside
/// them.
fn shift_outside(t: &c::TmTree, keep: usize, by: u32) -> c::TmTree {
    map_free(t, keep as u32, &|j, d| c::TmTree::Bound { i: j + by + d })
}

/// The proofs still to find in `t`. The current values it reads
/// (`TmTree::Now`) are listed with them, and are none.
fn proof_holes(t: &c::TmTree) -> impl Iterator<Item = u32> {
    t.holes()
        .into_iter()
        .filter_map(|(id, place)| place.is_none().then_some(id))
}

fn is_dependent(part: &c::TmTree, before: usize) -> bool {
    let names_one = std::cell::Cell::new(false);
    map_free(part, 0, &|j, d| {
        if (j as usize) < before {
            names_one.set(true);
        }
        c::TmTree::Bound { i: j + d }
    });
    names_one.get() || proof_holes(part).next().is_some()
}

/// An arm's condition from its parts, part `k` under a binder for each
/// before it: `p && q` is `And p q`, and `And p (p -> q)` where `q` uses
/// `p` (`logic.and.fact`), as `&&` written anywhere else is.
struct Whole {
    ty: c::TmTree,
    /// `(left, right, whether the right side takes the left)` of each
    /// `And`, outermost last.
    steps: Vec<(c::TmTree, c::TmTree, bool)>,
}

impl Whole {
    fn of(parts: &[c::TmTree]) -> Whole {
        let mut whole = Whole {
            ty: parts[0].clone(),
            steps: vec![],
        };
        for (k, part) in parts.iter().enumerate().skip(1) {
            let left = whole.ty.clone();
            let dependent = is_dependent(part, k);
            let right = if dependent {
                // under a proof of the left side, the parts before are its
                // projections
                let before = whole.parts_of(1, c::TmTree::Bound { i: 0 });
                t_::pi(left.clone(), at(part, &before, 1))
            } else {
                at(part, &vec![c::TmTree::Sort { u: 0.into() }; k], 0)
            };
            whole.ty = t_::and_prop(left.clone(), right.clone());
            whole.steps.push((left, right, dependent));
        }
        whole
    }

    /// Each part's proof from `proof`, one of the whole, `by` binders in.
    fn parts_of(&self, by: u32, proof: c::TmTree) -> Vec<c::TmTree> {
        let mut out = vec![];
        let mut rest = proof;
        for (left, right, dependent) in self.steps.iter().rev() {
            let (l, r) = (shift(left, by), shift(right, by));
            let side = |f: &str| t_::apps(t_::c(f, &[]), [l.clone(), r.clone(), rest.clone()]);
            let (a, b) = (side("And.left"), side("And.right"));
            out.push(if *dependent { t_::app(b, a.clone()) } else { b });
            rest = a;
        }
        out.push(rest);
        out.reverse();
        out
    }

    /// A proof of the whole from one of each part.
    fn of_parts(&self, proofs: &[c::TmTree]) -> c::TmTree {
        let mut whole = proofs[0].clone();
        for ((left, right, dependent), h) in self.steps.iter().zip(&proofs[1..]) {
            let h = if *dependent {
                t_::lam(left.clone(), shift(h, 1))
            } else {
                h.clone()
            };
            whole = t_::apps(
                t_::c("And.intro", &[]),
                [left.clone(), right.clone(), whole, h],
            );
        }
        whole
    }
}

/// The parts of `tele` past its witnesses, each under a binder for each
/// before it.
fn parts_of(mut tele: &c::TmTree, n: usize) -> Vec<c::TmTree> {
    let mut out = vec![];
    while out.len() < n
        && let c::TmTree::Pi { domain, body } = tele
    {
        out.push((**domain).clone());
        tele = body;
    }
    out
}

/// The head and the arguments of an application.
fn spine(t: &c::TmTree) -> (&c::TmTree, Vec<&c::TmTree>) {
    let mut args = vec![];
    let mut head = t;
    while let c::TmTree::App { f, a } = head {
        args.push(&**a);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// `Π xs. R args`: the binders' types and `R`'s arguments, where `t` is a
/// use of `name` under binders.
fn use_of<'t>(t: &'t c::TmTree, name: &str) -> Option<(Vec<&'t c::TmTree>, Vec<&'t c::TmTree>)> {
    let mut under = vec![];
    let mut t = t;
    while let c::TmTree::Pi { domain, body } = t {
        under.push(&**domain);
        t = body;
    }
    let (head, args) = spine(t);
    matches!(head, c::TmTree::Const { name: n, .. } if n == name).then_some((under, args))
}

fn pis(under: &[c::TmTree], body: c::TmTree) -> c::TmTree {
    under.iter().rev().fold(body, |b, d| t_::pi(d.clone(), b))
}

fn lams(under: &[c::TmTree], body: c::TmTree) -> c::TmTree {
    under.iter().rev().fold(body, |b, d| t_::lam(d.clone(), b))
}

// ---- the declaration -----------------------------------------------------

impl Types<'_> {
    /// A declared proposition's name and parameters.
    pub(super) fn prop_head(&self, p: &t::PropDecl) -> R<PropInfo> {
        let node = self.d.node;
        let path = self.d.path_of(self.d.path);
        let binders = self.generic_binders(node, &p.type_params)?;
        if binders.len() != p.type_params.len() {
            return unsupported(
                node,
                "a proposition whose type parameter is bound by a trait with logical members",
            );
        }
        let names = super::names_for(&p.type_params, &p.locals);
        let mut params = vec![];
        for (i, q) in p.params.iter().enumerate() {
            let ty = match self.d.ty(q.ty) {
                t::Ty::Proof(_) | t::Ty::Arrow { .. } => {
                    let mut s = Scope::new(&[], &[], &names);
                    let before: Vec<_> = (0..i as u32).map(t::LocalId).collect();
                    self.under_all(&before, &mut s, |s| self.entry_type(node, q.ty, s))?
                }
                _ => self.model_type(node, q.ty)?,
            };
            params.push(ty);
        }
        let sig = self.env.type_levels.get(path);
        let level_slots = binders
            .iter()
            .enumerate()
            .filter_map(|(i, (x, _))| {
                let marked = sig.is_some_and(|s| s.params.iter().any(|(n, m)| n == x && *m));
                marked.then_some(i)
            })
            .collect();
        Ok(PropInfo {
            level_slots,
            name: self.env.bound.get(path).map_or(path, |b| b).to_string(),
            generics: binders.into_iter().map(|(x, _)| x).collect(),
            fixed: params.len(),
            params,
            arms: None,
        })
    }

    /// Its ways to be proved, and the proofs their conditions leave to the
    /// search. `head` is [`Self::prop_head`]'s.
    pub(super) fn prop_info(
        &self,
        p: &t::PropDecl,
        mut head: PropInfo,
    ) -> R<(PropInfo, Vec<super::holes::Hole>)> {
        let names = super::names_for(&p.type_params, &p.locals);
        let params: Vec<_> = (0..p.params.len() as u32).map(t::LocalId).collect();
        let mut s = Scope::new(&[], &[], &names);
        s.holes = Some(vec![]);
        let mut arms = vec![];
        for a in p.arms.iter().flatten() {
            let mut domains = vec![];
            let mut before = params.iter().map(|x| Some(*x)).collect::<Vec<_>>();
            for w in &a.witnesses {
                let l = self.d_fn_local(self.d.node, *w)?;
                let ty = s.under_each(&before, |s| match self.d.ty(l.ty) {
                    t::Ty::Proof(_) | t::Ty::Arrow { .. } => self.entry_type(l.node, l.ty, s),
                    _ => self.model_type(l.node, l.ty),
                })?;
                domains.push(ty);
                before.push(Some(*w));
            }
            let mut this = vec![];
            for part in &a.parts {
                let ty = s.under_each(&before, |s| self.under_lets(&a.stmts, &part.prop, s))?;
                this.push(use_of(&ty, &head.name).is_some());
                domains.push(ty);
                before.push(part.name);
            }
            arms.push(ArmInfo {
                name: a.name.clone(),
                witnesses: a.witnesses.len(),
                parts: this,
                tele: pis(&domains, t_::c("True", &[])),
            });
        }
        head.fixed = fixed(&head, &arms);
        head.arms = Some(arms);
        Ok((head, s.holes.take().unwrap_or_default()))
    }

    /// A part of a condition under what its arm's block binds, each `let`
    /// at its value: a self-reference stands bare in the declaration.
    fn under_lets(&self, stmts: &[t::Stmt], prop: &t::Expr, s: &mut Scope) -> R<c::TmTree> {
        let Some((first, rest)) = stmts.split_first() else {
            return self.term(prop, s);
        };
        let t::Stmt::Let {
            pat:
                t::Pat {
                    kind:
                        t::PatKind::Bind {
                            local, sub: None, ..
                        },
                    ..
                },
            init: Some(e),
            els: None,
            ..
        } = first
        else {
            return unsupported(prop.node, "this statement before a condition");
        };
        let value = self.term(e, s)?;
        let body = s.under(Some(*local), |s| self.under_lets(rest, prop, s))?;
        Ok(instantiate(&body, &value))
    }

    /// The kernel's declaration of the proposition `info`.
    pub(super) fn prop_family(
        &self,
        info: &PropInfo,
        holes: Vec<super::holes::Hole>,
    ) -> R<PendingProp> {
        let node = self.d.node;
        let levels: Vec<_> = (0..info.level_slots.len() as u32)
            .map(Level::param)
            .collect();
        let mut sorts = vec![1.into(); info.generics.len()];
        for (&i, u) in info.level_slots.iter().zip(&levels) {
            sorts[i] = u.clone();
        }
        let vars = info
            .generics
            .iter()
            .cloned()
            .zip(sorts.iter().cloned())
            .collect::<Vec<_>>();
        let over_generics = |mut t: c::TmTree| {
            self.env.field_levels(&mut t, &vars);
            for (x, u) in info.generics.iter().zip(&sorts).rev() {
                let Some(body) = abstract_var(&t, x, 0) else {
                    return unsupported(node, "a generic proposition with this condition");
                };
                t = t_::pi(c::TmTree::Sort { u: u.clone() }, body);
            }
            Ok(t)
        };
        let n = info.params.len();
        let ctors = info
            .arms
            .iter()
            .flatten()
            .map(|a| {
                // the proposition itself, under the witnesses and parts
                let inner = (a.witnesses + a.parts.len()) as u32;
                let whole = t_::apps(
                    t_::at_levels(&info.name, levels.clone()),
                    info.generics
                        .iter()
                        .map(|x| c::TmTree::Var { x: x.clone() })
                        .chain((0..n as u32).map(|i| c::TmTree::Bound {
                            i: inner + n as u32 - 1 - i,
                        })),
                );
                let mut domains = vec![];
                let mut tele = &a.tele;
                while let c::TmTree::Pi { domain, body } = tele {
                    domains.push((**domain).clone());
                    tele = body;
                }
                let ty = over_generics(pis(&info.params, pis(&domains, whole)))?;
                Ok((format!("{}.{}", info.name, a.name), ty))
            })
            .collect::<R<Vec<_>>>()?;
        Ok(PendingProp {
            level_params: levels.len() as u32,
            name: info.name.clone(),
            file: self.d.file,
            node,
            params: (info.generics.len() + info.fixed) as u32,
            ty: over_generics(pis(&info.params, c::TmTree::Sort { u: 0.into() }))?,
            ctors,
            holes,
        })
    }
}

/// How many leading parameters every self-reference passes on unchanged
/// (`logic.prop.decl.uniform`).
fn fixed(info: &PropInfo, arms: &[ArmInfo]) -> usize {
    let n = info.params.len();
    let mut fixed = n;
    for a in arms {
        let mut tele = &a.tele;
        // binders below the parameters where `tele` stands
        let mut depth = 0;
        while let c::TmTree::Pi { domain, body } = tele {
            if let Some((under, args)) = use_of(domain, &info.name) {
                let here = depth + under.len();
                let same = args[info.generics.len()..]
                    .iter()
                    .enumerate()
                    .take_while(|(i, a)| {
                        ***a == c::TmTree::Bound {
                            i: (here + n - 1 - i) as u32,
                        }
                    })
                    .count();
                fixed = fixed.min(same);
            }
            tele = body;
            depth += 1;
        }
    }
    fixed
}

// ---- a proof built from an arm, and one taken apart ----------------------

/// A proposition applied: its information, and its type and value
/// arguments.
struct Applied<'e> {
    levels: Vec<Level>,
    info: &'e PropInfo,
    generics: Vec<c::TmTree>,
    args: Vec<c::TmTree>,
}

impl Applied<'_> {
    /// `tele` of one of its arms, or anything over its parameters, here.
    fn here(&self, t: &c::TmTree) -> c::TmTree {
        let t = super::Types::signature_at(t, &self.levels);
        let t = at(&t, &self.args, 0);
        let s: Vec<_> = self
            .info
            .generics
            .iter()
            .cloned()
            .zip(self.generics.iter().cloned())
            .collect();
        super::holes::subst_under(&t, &s)
    }

    fn shifted(&self, by: u32) -> Self {
        Applied {
            levels: self.levels.clone(),
            info: self.info,
            generics: self.generics.clone(),
            args: self.args.iter().map(|a| shift(a, by)).collect(),
        }
    }

    fn all(&self) -> impl Iterator<Item = c::TmTree> + '_ {
        self.generics.iter().chain(&self.args).cloned()
    }
}

/// A proof taken apart by a `let` that binds no witness.
pub(super) struct PartsApart {
    /// The arm's whole condition, and its proof.
    pub prop: c::TmTree,
    pub value: c::TmTree,
    /// Each name with its proposition and its proof, under a binder for the
    /// proof of the whole.
    pub named: Vec<(t::LocalId, c::TmTree, c::TmTree)>,
}

/// A smaller name of a lemma that recurses on a proof
/// (`logic.fn.total.prop`), or the parameter itself.
#[derive(Clone)]
pub(super) struct Smaller {
    local: t::LocalId,
    /// The binder of its proof of `R.$with`, and the arguments of `R`
    /// there, at that binder's depth.
    with: usize,
    args: Vec<c::TmTree>,
    /// The binder of what the lemma says there; none for the parameter.
    result: Option<usize>,
    /// How many arguments the smaller proof takes (`forall`, `==>`).
    under: usize,
}

/// The recursion on a proof that a lemma's body is under.
pub(super) struct Recursion {
    /// The proof parameter, among the fn's binders.
    param: usize,
    /// What the lemma says at a proof, `M`, and the depth it stands at.
    motive: c::TmTree,
    depth: usize,
    /// Which of the fn's binders `M` takes; the others stay as they are.
    taken: Vec<usize>,
    /// The proposition's indices at the parameter, each over the fn's
    /// binders before it, with its type.
    indices: Vec<(c::TmTree, c::TmTree)>,
}

fn here(s: &Scope, position: usize) -> c::TmTree {
    c::TmTree::Bound {
        i: (s.binder_count() - 1 - position) as u32,
    }
}

impl<'a> Types<'a> {
    /// `prop`, a proposition as it stands, where it is a declared one with
    /// its arms known.
    fn applied(&self, prop: &c::TmTree) -> Option<Applied<'a>> {
        let (head, args) = spine(prop);
        let c::TmTree::Const { name, levels } = head else {
            return None;
        };
        let info = self.env.prop_named(name)?;
        info.arms.as_ref()?;
        let n = info.generics.len();
        if args.len() != n + info.params.len() {
            return None;
        }
        Some(Applied {
            levels: levels.clone(),
            info,
            generics: args[..n].iter().map(|a| (*a).clone()).collect(),
            args: args[n..].iter().map(|a| (*a).clone()).collect(),
        })
    }

    /// `prop` applied to its type arguments and arguments
    /// (`logic.prop.decl`).
    pub(super) fn prop_app(
        &self,
        node: t::NodeId,
        prop: t::PathId,
        types: &[t::TyId],
        args: &[t::Expr],
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let path = self.d.path_of(prop);
        let name = self.env.bound.get(path).map_or(path, |b| b);
        let images = types
            .iter()
            .map(|ty| self.image(node, *ty))
            .collect::<R<Vec<_>>>()?;
        // its own declaration reads its parameters where it stands
        let own;
        let info = match (self.env.prop_named(name), &self.d.kind) {
            (Some(info), _) => info,
            (None, t::DeclKind::Prop(p)) if path == self.d.path_of(self.d.path) => {
                own = self.prop_head(p)?;
                &own
            }
            (None, _) => {
                return unsupported(node, "a proposition whose parameters do not lower");
            }
        };
        let vars: Vec<_> = info
            .level_slots
            .iter()
            .enumerate()
            .map(|(i, &slot)| (info.generics[slot].clone(), Level::param(i as u32)))
            .collect();
        let levels = info
            .level_slots
            .iter()
            .filter_map(|&i| images.get(i))
            .map(|ty| {
                if path == self.d.path_of(self.d.path) {
                    self.env.level_under(ty, &vars)
                } else {
                    self.scoped_level(ty)
                }
            })
            .collect::<Vec<_>>();
        let mut f = t_::apps(t_::at_levels(name, levels), images);
        let params = &info.params;
        for (a, domain) in args.iter().zip(params) {
            let mut v = self.term(a, s)?;
            if *domain == t_::c("Int", &[]) && self.is_nat(a)? {
                v = t_::int_of_nat(v);
            }
            f = t_::app(f, v);
        }
        Ok(f)
    }

    /// A proof of the declared proposition `found` where one of `due`, another,
    /// is due.
    pub(super) fn other_proposition(
        &self,
        node: t::NodeId,
        found: &str,
        due: &str,
    ) -> super::Unsupported {
        let short = |path: &str| path.rsplit("::").next().unwrap_or(path).to_string();
        super::Unsupported {
            node,
            file: None,
            construct: "a proof of another proposition".into(),
            diagnostic: Some(super::SourceError {
                file: self.d.file,
                code: proverb_types::codes::MISMATCH.0,
                message: super::SourceMessage::Text(
                    format!(
                        "this proves `{}`, and a proof of `{}` is due",
                        short(found),
                        short(due)
                    )
                    .into(),
                ),
                help: "Build the proof from a way to prove the proposition that is due.".into(),
            }),
            internal: false,
        }
    }

    /// The name of the declared proposition `p` is, if it is one.
    pub(super) fn declared<'p>(&self, p: &'p c::TmTree) -> Option<&'p str> {
        let mut head = p;
        while let c::TmTree::App { f, .. } = head {
            head = f;
        }
        match head {
            c::TmTree::Const { name, .. } => self.env.prop_named(name).map(|_| name.as_str()),
            _ => None,
        }
    }

    /// `exists |x: T, ..| p` is `Exists<T>(|x: T| ..)`
    /// (`logic.prop.exists`).
    pub(super) fn exists(
        &self,
        node: t::NodeId,
        binders: &[t::LocalId],
        body: &t::Expr,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let Some((x, rest)) = binders.split_first() else {
            return self.term(body, s);
        };
        let Some(path) = self.env.exists.as_deref() else {
            return unsupported(node, "an existential proposition");
        };
        let l = self.d_fn_local(node, *x)?;
        let domain = self.logical_type(l.node, l.ty)?;
        let body = s.under(Some(*x), |s| self.exists(node, rest, body, s))?;
        Ok(t_::apps(
            t_::at_levels(path, [self.scoped_level(&domain)]),
            [domain.clone(), t_::lam(domain, body)],
        ))
    }

    /// `Arm(w, ..) @ h` and `Arm(w, ..) @ (h1, .., hn)`
    /// (`logic.prop.build`): the constructor, proving `goal`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build_proof(
        &self,
        e: &t::Expr,
        prop: t::PathId,
        arm: &str,
        witnesses: &[t::Expr],
        proofs: &[t::Expr],
        goal: Option<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let goal = match goal {
            Some(g) => g,
            None => self.stated_proposition(e, s)?,
        };
        let goal = beta_head(goal);
        let Some(of) = self.applied(&goal) else {
            return unsupported(
                e.node,
                "a proof built where another proposition than its own is due",
            );
        };
        let path = self.d.path_of(prop);
        if self.env.bound.get(path).map_or(path, |b| b) != of.info.name {
            return Err(self.other_proposition(e.node, path, &of.info.name));
        }
        let Some((k, a)) = of
            .info
            .arms
            .iter()
            .flatten()
            .enumerate()
            .find(|(_, a)| a.name == arm)
        else {
            return unsupported(e.node, "a proof built where another proposition is due");
        };
        let mut tele = of.here(&a.tele);
        let mut args = vec![];
        for w in witnesses {
            let c::TmTree::Pi { domain, body } = tele else {
                return unsupported(w.node, "a way to prove a proposition with this many values");
            };
            let domain = beta_head(Arc::unwrap_or_clone(domain));
            let mut v = self.proof_at(w, &domain, s)?;
            if domain == t_::c("Int", &[]) && self.is_nat(w)? {
                v = t_::int_of_nat(v);
            }
            tele = instantiate(&body, &v);
            args.push(v);
        }
        let tele = self.with_own_holes(e.node, tele, s)?;
        let parts = parts_of(&tele, a.parts.len());
        let ctor = |parts: Vec<c::TmTree>, by: u32| {
            t_::apps(
                t_::at_levels(&of.info.ctor(k), of.levels.clone()),
                of.shifted(by)
                    .all()
                    .chain(args.iter().map(|w| shift(w, by)))
                    .chain(parts),
            )
        };
        match proofs {
            [h] if parts.len() > 1 && !matches!(h.kind, t::ExprKind::Hole) => {
                let whole = Whole::of(&parts);
                let proof = self.proof_at(h, &whole.ty, s)?;
                let from = whole.parts_of(1, c::TmTree::Bound { i: 0 });
                Ok(c::TmTree::LetE {
                    ty: Arc::new(whole.ty),
                    value: Arc::new(proof),
                    body: Arc::new(ctor(from, 1)),
                })
            }
            _ => {
                let mut vals: Vec<c::TmTree> = vec![];
                for (i, part) in parts.iter().enumerate() {
                    let due = beta_head(at(part, &vals, 0));
                    vals.push(match proofs {
                        // `@ _`: each part is left to the search, with the
                        // ones before it proved
                        [h] if parts.len() > 1 => self.found_at(h.node, &due, s)?,
                        _ => match proofs.get(i) {
                            Some(h) => self.proof_at(h, &due, s)?,
                            None => {
                                return unsupported(e.node, "a proof with this many parts");
                            }
                        },
                    });
                }
                Ok(ctor(vals, 0))
            }
        }
    }

    /// `e`, a proof due at `goal` or a value.
    fn proof_at(&self, e: &t::Expr, goal: &c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        if !matches!(self.d.ty(e.ty), t::Ty::Proof(_)) && !matches!(e.kind, t::ExprKind::Hole) {
            return self.term(e, s);
        }
        match e.kind {
            t::ExprKind::Hole => self.found_at(e.node, goal, s),
            _ => {
                s.set_goal(goal.clone());
                let value = self.term(e, s)?;
                self.written_at(e, value, goal, s)
            }
        }
    }

    /// `t`, whose holes are another declaration's, with holes of its own
    /// where it stands: each is the same proposition, found again.
    fn with_own_holes(&self, node: t::NodeId, t: c::TmTree, s: &mut Scope) -> R<c::TmTree> {
        let mut own: Vec<(u32, u32)> = vec![];
        for id in proof_holes(&t) {
            if !own.iter().any(|(x, _)| *x == id) {
                let new = self.fresh_hole(node, "", s)?;
                s.strategies.push((new, node));
                own.push((id, new));
            }
        }
        Ok(if own.is_empty() { t } else { t.renumber(&own) })
    }

    /// Whether a `match` with these arms on `scrutinee` takes a proof
    /// apart, and if so its proposition.
    pub(super) fn taken_apart(
        &self,
        scrutinee: &t::Expr,
        proof: &c::TmTree,
        s: &mut Scope,
    ) -> R<Option<c::TmTree>> {
        let prop = beta_head(self.proof_type(scrutinee, proof, s)?);
        Ok(self.applied(&prop).is_some().then_some(prop))
    }

    /// A `match` or `let` on `proof`, a proof of `prop`, proving `goal`
    /// (`logic.prop.match`). `arm` gives each arm's pattern and what to
    /// lower in it: called with the arm's name.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn match_proof<'p>(
        &self,
        node: t::NodeId,
        scrutinee: &t::Expr,
        proof: c::TmTree,
        prop: &c::TmTree,
        goal: &c::TmTree,
        pats: &mut dyn FnMut(&str) -> Option<&'p t::Pat>,
        body: &mut dyn FnMut(&str, c::TmTree, &mut Scope) -> R<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let mut of = self.applied(prop).expect("the caller found it applied");
        // a smaller name of the lemma being defined gives its results too
        let smaller = super::logic::named_local(scrutinee)
            .and_then(|x| s.smaller_named(x))
            .filter(|m| m.under == 0)
            .cloned();
        if let Some(m) = &smaller {
            if s.rewritten_since(m.local, m.with) {
                return unsupported(
                    node,
                    "a recursion on a proof whose proposition a `rewrite` has changed",
                );
            }
            of.args = m
                .args
                .iter()
                .map(|a| shift(a, (s.binder_count() - m.with) as u32))
                .collect();
        }
        let mut minors = vec![];
        for (k, a) in of.info.arms.iter().flatten().enumerate() {
            let Some(pat) = pats(&a.name) else {
                return unsupported(node, "a `match` on a proof that misses a case");
            };
            minors.push(self.proof_arm(
                &of,
                k,
                pat,
                &proof,
                prop,
                goal,
                smaller.is_some(),
                body,
                s,
            )?);
        }
        if of.info.name == OR {
            return Ok(t_::apps(
                t_::c("Or.elim", &[]),
                of.args
                    .into_iter()
                    .chain([goal.clone(), proof])
                    .chain(minors),
            ));
        }
        let fixed = of.info.fixed;
        Ok(match (smaller, s.recursion()) {
            (Some(m), Some(r)) => {
                let motive = shift(&r.motive, (s.binder_count() - r.depth) as u32);
                let mut args: Vec<_> = of.all().collect();
                let rest = args.split_off(of.generics.len() + fixed);
                let [cases, ..] = derived_names(&derived_names(&of.info.name)[1]);
                t_::apps(
                    t_::at_levels(&cases, of.levels.clone()),
                    args.into_iter()
                        .chain([motive])
                        .chain(rest)
                        .chain([goal.clone()])
                        .chain(minors)
                        .chain([here(s, m.with)]),
                )
            }
            _ => {
                let [cases, ..] = derived_names(&of.info.name);
                t_::apps(
                    t_::at_levels(&cases, of.levels.clone()),
                    of.all().chain([goal.clone()]).chain(minors).chain([proof]),
                )
            }
        })
    }

    /// `let P::Arm @ (h, ..) = e;`, where that is `P`'s one arm and has no
    /// witnesses (`logic.prop.match.let`).
    pub(super) fn parts_apart(&self, pat: &t::Pat, e: &t::Expr, s: &mut Scope) -> R<PartsApart> {
        let t::PatKind::Proof { names, .. } = &pat.kind else {
            unreachable!("the caller found a pattern of a proof");
        };
        let proof = self.term(e, s)?;
        let prop = self.taken_apart(e, &proof, s)?;
        let of = prop.as_ref().and_then(|p| self.applied(p));
        let (Some(prop), Some(of)) = (&prop, of) else {
            return unsupported(pat.node, "a `let` on a proof of this proposition");
        };
        let [arm] = &of.info.arms.as_ref().expect("with arms")[..] else {
            return unsupported(pat.node, "a `let` on a proof with several arms");
        };
        if arm.witnesses > 0 {
            return unsupported(pat.node, "a witness bound outside a proof");
        }
        let n = arm.parts.len();
        let tele = self.with_own_holes(pat.node, of.here(&arm.tele), s)?;
        let parts = parts_of(&tele, n);
        let whole = Whole::of(&parts);
        let every = t::Pat {
            node: pat.node,
            ty: pat.ty,
            kind: t::PatKind::Wild,
        };
        let value = self.match_proof(
            pat.node,
            e,
            proof,
            prop,
            &whole.ty,
            &mut |_| Some(&every),
            &mut |_, _, _| {
                let inside: Vec<_> = parts
                    .iter()
                    .enumerate()
                    .map(|(i, p)| shift_outside(p, i, n as u32))
                    .collect();
                let bound: Vec<_> = (0..n as u32)
                    .rev()
                    .map(|i| c::TmTree::Bound { i })
                    .collect();
                Ok(Whole::of(&inside).of_parts(&bound))
            },
            s,
        )?;
        let named = if names.len() == n {
            let proved = whole.parts_of(1, c::TmTree::Bound { i: 0 });
            names
                .iter()
                .enumerate()
                .filter_map(|(i, x)| {
                    let part = beta_head(at(&shift_outside(&parts[i], i, 1), &proved[..i], 0));
                    Some(((*x)?, part, proved[i].clone()))
                })
                .collect()
        } else {
            let all = names.first().copied().flatten();
            all.map(|x| (x, shift(&whole.ty, 1), c::TmTree::Bound { i: 0 }))
                .into_iter()
                .collect()
        };
        Ok(PartsApart {
            prop: whole.ty,
            value,
            named,
        })
    }

    /// What arm `k` proves, a function of its witnesses and parts. In a
    /// lemma that recurses on this proof (`with`), each self-reference is
    /// two binders: its proof of `R.$with` and what the lemma says there.
    #[allow(clippy::too_many_arguments)]
    fn proof_arm(
        &self,
        of: &Applied<'a>,
        k: usize,
        pat: &t::Pat,
        proof: &c::TmTree,
        prop: &c::TmTree,
        goal: &c::TmTree,
        with: bool,
        body: &mut dyn FnMut(&str, c::TmTree, &mut Scope) -> R<c::TmTree>,
        s: &mut Scope,
    ) -> R<c::TmTree> {
        let a = &of.info.arms.as_ref().expect("with arms")[k];
        let base = s.binder_count();
        let marks = s.marks();
        let (witnesses, names): (&[t::Pat], &[Option<t::LocalId>]) = match &pat.kind {
            t::PatKind::Proof {
                witnesses, names, ..
            } => (witnesses, names),
            _ => (&[], &[]),
        };
        let mut domains = vec![];
        let mut tele = of.here(&a.tele);
        for i in 0..a.witnesses {
            let c::TmTree::Pi { domain, body } = tele else {
                unreachable!("an arm's telescope has its witnesses");
            };
            let local = match witnesses.get(i).map(|w| &w.kind) {
                Some(t::PatKind::Bind {
                    local, sub: None, ..
                }) => Some(*local),
                None | Some(t::PatKind::Wild) => None,
                Some(_) => return unsupported(pat.node, "this pattern of a witness"),
            };
            s.push_named(local, &domain);
            domains.push(Arc::unwrap_or_clone(domain));
            tele = Arc::unwrap_or_clone(body);
        }
        let tele = self.with_own_holes(pat.node, tele, s)?;
        let parts = parts_of(&tele, a.parts.len());
        let at_parts = s.binder_count();
        // a proof of each part, where it was bound
        let mut proofs: Vec<(c::TmTree, usize)> = vec![];
        let one = names.len() == a.parts.len();
        for (i, &this) in a.parts.iter().enumerate() {
            let by = (s.binder_count() - at_parts) as u32;
            let vals: Vec<c::TmTree> = proofs
                .iter()
                .map(|(v, d)| shift(v, (s.binder_count() - d) as u32))
                .collect();
            let ty = beta_head(at(&parts[i], &vals, by));
            let name = names.get(i).copied().flatten().filter(|_| one);
            if !(this && with) {
                let d = s.binder_count();
                s.push_named(name, &ty);
                domains.push(ty);
                proofs.push((c::TmTree::Bound { i: 0 }, d + 1));
                continue;
            }
            let r = s.recursion().expect("a smaller name in a lemma");
            let motive = shift(&r.motive, (s.binder_count() - r.depth) as u32);
            let Some((under, args)) = use_of(&ty, &of.info.name) else {
                unreachable!("a self-reference uses the proposition");
            };
            let under: Vec<_> = under.into_iter().cloned().collect();
            let args: Vec<_> = args.into_iter().cloned().collect();
            let u = under.len() as u32;
            let (first, rest) = args.split_at(of.generics.len() + of.info.fixed);
            let motive = shift(&motive, u);
            let [_, with_name, forget, _] = derived_names(&of.info.name);
            let applied = |f: &str| {
                t_::apps(
                    t_::at_levels(f, of.levels.clone()),
                    first
                        .iter()
                        .cloned()
                        .chain([motive.clone()])
                        .chain(rest.iter().cloned()),
                )
            };
            let with_ty = pis(&under, applied(&with_name));
            let result_ty = shift(
                &pis(&under, t_::apps(motive.clone(), rest.iter().cloned())),
                1,
            );
            let position = s.binder_count();
            s.push_named(None, &with_ty);
            s.push_named(None, &result_ty);
            // the proof of `R` itself, under the two
            let vars = (0..u).rev().map(|i| c::TmTree::Bound { i });
            let forgot = t_::app(
                shift_outside(&applied(&forget), u as usize, 2),
                t_::apps(c::TmTree::Bound { i: u + 1 }, vars),
            );
            let under: Vec<_> = under
                .iter()
                .enumerate()
                .map(|(i, d)| shift_outside(d, i, 2))
                .collect();
            proofs.push((lams(&under, forgot), s.binder_count()));
            if let Some(local) = name {
                s.push_smaller(Smaller {
                    local,
                    with: position,
                    args: args[of.generics.len()..].to_vec(),
                    result: Some(position + 1),
                    under: under.len(),
                });
            }
            domains.push(with_ty);
            domains.push(result_ty);
        }
        // What no binder of the arm is: the name of a self-reference's own
        // proof, of the whole condition, or of the proof matched.
        let mut lets: Vec<(t::LocalId, c::TmTree, c::TmTree, usize)> = vec![];
        let end = s.binder_count();
        let by = (end - at_parts) as u32;
        let proved: Vec<c::TmTree> = proofs
            .iter()
            .map(|(v, d)| shift(v, (end - d) as u32))
            .collect();
        if one {
            for (i, x) in names.iter().enumerate() {
                if let Some(x) = x
                    && a.parts[i]
                    && with
                {
                    let ty = beta_head(at(&parts[i], &proved[..i], by));
                    lets.push((*x, ty, proved[i].clone(), end));
                }
            }
        } else if let [Some(x)] = names {
            let parts: Vec<_> = parts
                .iter()
                .enumerate()
                .map(|(i, p)| shift_outside(p, i, by))
                .collect();
            let whole = Whole::of(&parts);
            let value = whole.of_parts(&proved);
            lets.push((*x, whole.ty, value, end));
        }
        if let t::PatKind::Bind {
            local, sub: None, ..
        } = &pat.kind
        {
            let by = (end - base) as u32;
            lets.push((*local, shift(prop, by), shift(proof, by), end));
        }
        let mut written = vec![];
        for (x, ty, value, depth) in lets {
            let by = (s.binder_count() - depth) as u32;
            let (ty, value) = (shift(&ty, by), shift(&value, by));
            s.push_named(Some(x), &ty);
            written.push((ty, value));
        }
        let due = shift(goal, (s.binder_count() - base) as u32);
        let inner = body(&a.name, due, s);
        s.reset(base, marks);
        let mut inner = inner?;
        for (ty, value) in written.into_iter().rev() {
            inner = c::TmTree::LetE {
                ty: Arc::new(ty),
                value: Arc::new(value),
                body: Arc::new(inner),
            };
        }
        Ok(lams(&domains, inner))
    }

    // ---- recursion on a proof --------------------------------------------

    /// The parameters of a lemma that a recursive call may be smaller at: a
    /// proof of a declared proposition that refers to itself.
    pub(super) fn proof_parameters(&self, domains: &[c::TmTree]) -> Vec<usize> {
        (0..domains.len())
            .filter(|&j| {
                self.applied(&beta_head(domains[j].clone()))
                    .is_some_and(|a| a.info.recursive())
            })
            .collect()
    }

    /// The body of a lemma that recurses on its parameter `p`, under its
    /// binders `locals` of types `domains`, proving `ret`
    /// (`logic.fn.total.prop`): `R.$induct` at what the lemma says for
    /// every value of the binders that may change, `body` lowered where
    /// the smaller proofs and their results are at hand.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn recurse_on_proof(
        &self,
        p: usize,
        locals: &[t::LocalId],
        domains: &[c::TmTree],
        ret: &c::TmTree,
        s: &mut Scope,
        body: &mut dyn FnMut(c::TmTree, &mut Scope) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        let n = locals.len();
        let prop = beta_head(domains[p].clone());
        let of = self.applied(&prop).expect("a declared proposition");
        let fixed = of.info.fixed;
        // The binders the fixed parameters are written with stay outside,
        // and those their types mention.
        let mut outside = vec![false; n];
        for a in &of.args[..fixed] {
            mark(a, p, &mut outside);
        }
        for j in (0..n).rev() {
            if outside[j] {
                mark(&domains[j], j, &mut outside);
            }
        }
        let taken: Vec<usize> = (0..n).filter(|&j| !outside[j]).collect();
        let own = |j: usize, depth: usize| c::TmTree::Bound {
            i: (depth - 1 - j) as u32,
        };
        // where the lemma's own binders stand
        let start = s.binder_count();
        debug_assert_eq!(start, 0, "a lemma's body stands under nothing");
        let args_out: Vec<c::TmTree> = of.args[..fixed]
            .iter()
            .map(|a| shift(a, (n - p) as u32))
            .collect();
        let index_tys: Vec<c::TmTree> = of.info.params[fixed..]
            .iter()
            .enumerate()
            .map(|(q, ty)| {
                // over the fixed parameters alone
                // (`logic.prop.decl.uniform`): the indices before it are
                // not in it
                let mut vals = args_out.clone();
                vals.extend(std::iter::repeat_n(c::TmTree::Sort { u: 0.into() }, q));
                let of = Applied {
                    levels: of.levels.clone(),
                    info: of.info,
                    generics: of.generics.clone(),
                    args: vals,
                };
                of.here(ty)
            })
            .collect();
        let ni = index_tys.len();
        // The telescope from depth `depth`, whose last `ni + extra`
        // binders are the indices and `extra` more: the taken binders, then
        // `index = its value` for each, then what the lemma proves.
        let telescope = |extra: usize| -> (Vec<c::TmTree>, c::TmTree, Vec<c::TmTree>) {
            let first = n + ni + extra;
            let vals = |depth: usize, upto: usize| -> Vec<c::TmTree> {
                (0..upto)
                    .map(|j| match taken.iter().position(|&t| t == j) {
                        Some(at) => own(first + at, depth),
                        None => own(j, depth),
                    })
                    .collect()
            };
            let mut binders = vec![];
            for (q, &j) in taken.iter().enumerate() {
                let depth = first + q;
                binders.push(at(&domains[j], &vals(depth, j), depth as u32));
            }
            for (q, a) in of.args[fixed..].iter().enumerate() {
                let depth = first + taken.len() + q;
                let ty = shift(&index_tys[q], (depth - n) as u32);
                binders.push(t_::eq(
                    ty,
                    own(n + q, depth),
                    at(a, &vals(depth, p), depth as u32),
                ));
            }
            let depth = first + binders.len();
            (
                binders,
                at(ret, &vals(depth, n), depth as u32),
                vals(depth, n),
            )
        };
        let idx: Vec<c::TmTree> = index_tys
            .iter()
            .enumerate()
            .map(|(q, ty)| shift(ty, q as u32))
            .collect();
        let (binders, said, _) = telescope(0);
        let motive = lams(&idx, pis(&binders, said));
        let [_, with_name, _, induct] = derived_names(&of.info.name);
        // The step: the lemma's body where `R.$with` is a proof.
        let (binders, said, vals) = telescope(1);
        let with_at = |indices: Vec<c::TmTree>, depth: usize| {
            let by = (depth - n) as u32;
            t_::apps(
                t_::at_levels(&with_name, of.levels.clone()),
                of.generics
                    .iter()
                    .cloned()
                    .chain(args_out.iter().map(|a| shift(a, by)))
                    .chain([shift(&motive, by)])
                    .chain(indices),
            )
        };
        let with_ty = with_at((0..ni).map(|q| own(n + q, n + ni)).collect(), n + ni);
        let depth = n + ni + 1 + binders.len();
        // the proof of `R.$with` at the parameter's own indices, moved
        // along each equation in turn
        let goals: Vec<c::TmTree> = of.args[fixed..]
            .iter()
            .map(|a| at(a, &vals[..p], depth as u32))
            .collect();
        let mut moved = own(n + ni, depth);
        for q in 0..ni {
            let body_at: Vec<c::TmTree> = (0..ni)
                .map(|r| match r.cmp(&q) {
                    std::cmp::Ordering::Less => shift(&goals[r], 2),
                    std::cmp::Ordering::Equal => c::TmTree::Bound { i: 1 },
                    std::cmp::Ordering::Greater => own(n + r, depth + 2),
                })
                .collect();
            moved = along(
                &shift(&index_tys[q], (depth - n) as u32),
                &own(n + q, depth),
                &goals[q],
                &own(n + ni + 1 + taken.len() + q, depth),
                with_at(body_at, depth + 2),
                moved,
            );
        }
        let moved_ty = with_at(goals.clone(), depth);
        // Lower the body there.
        for j in 0..n {
            s.push_named(outside[j].then_some(locals[j]), &domains[j]);
        }
        for ty in idx.iter().chain([&with_ty]) {
            s.push_named(None, ty);
        }
        for (q, ty) in binders.iter().enumerate() {
            s.push_named(taken.get(q).map(|&j| locals[j]), ty);
        }
        let position = s.binder_count();
        s.push_named(None, &moved_ty);
        s.set_recursion(Some(Recursion {
            param: p,
            motive: motive.clone(),
            depth: n,
            taken: taken.clone(),
            indices: of.args[fixed..]
                .iter()
                .cloned()
                .zip(index_tys.iter().cloned())
                .collect(),
        }));
        let marks = s.marks();
        s.push_smaller(Smaller {
            local: locals[p],
            with: position,
            args: args_out
                .iter()
                .map(|a| shift(a, (depth - n) as u32))
                .chain(goals)
                .collect(),
            result: None,
            under: 0,
        });
        let inner = body(shift(&said, 1), s);
        s.reset(start, marks);
        s.set_recursion(None);
        let step = lams(
            &idx,
            t_::lam(
                with_ty,
                lams(
                    &binders,
                    c::TmTree::LetE {
                        ty: Arc::new(moved_ty),
                        value: Arc::new(moved),
                        body: Arc::new(inner?),
                    },
                ),
            ),
        );
        let indices: Vec<c::TmTree> = of.args[fixed..]
            .iter()
            .map(|a| shift(a, (n - p) as u32))
            .collect();
        let refls: Vec<_> = indices
            .iter()
            .zip(&index_tys)
            .map(|(a, ty)| t_::apps(t_::c("Eq.refl", &[1]), [ty.clone(), a.clone()]))
            .collect();
        Ok(t_::apps(
            t_::at_levels(&induct, of.levels.clone()),
            of.generics
                .iter()
                .cloned()
                .chain(args_out)
                .chain([motive, step])
                .chain(indices)
                .chain([own(p, n)])
                .chain(taken.iter().map(|&j| own(j, n)))
                .chain(refls),
        ))
    }

    /// A recursive call of a lemma that recurses on a proof, its binders at
    /// the call `vals`: what the lemma says at the smaller proof `smaller`,
    /// the argument there. None where that is no smaller name.
    pub(super) fn call_on_smaller(
        &self,
        smaller: &t::Expr,
        vals: &[c::TmTree],
        locals: &[t::LocalId],
        s: &Scope,
    ) -> Option<R<c::TmTree>> {
        let r = s.recursion()?;
        let (name, under) = match &smaller.kind {
            t::ExprKind::ApplyProof { proof, args } => (&**proof, args.len()),
            _ => (smaller, 0),
        };
        let m = super::logic::named_local(name).and_then(|x| s.smaller_named(x))?;
        let result = m.result?;
        if m.under != under {
            return None;
        }
        if s.rewritten_since(m.local, m.with) {
            return Some(unsupported(
                smaller.node,
                "a recursion on a proof whose proposition a `rewrite` has changed",
            ));
        }
        // the binders the lemma does not take are the same in the call
        for j in 0..locals.len() {
            if !r.taken.contains(&j) && s.local_at(locals[j]).as_ref() != Some(&vals[j]) {
                return Some(unsupported(
                    smaller.node,
                    "a recursive call at other fixed parameters of its proposition",
                ));
            }
        }
        let (_, given) = spine(&vals[r.param]);
        let given = given[given.len() - under..].iter().map(|a| (*a).clone());
        let refls = r.indices.iter().map(|(a, ty)| {
            let a = at(a, &vals[..r.param], s.binder_count() as u32);
            let ty = shift(ty, (s.binder_count() - r.depth) as u32);
            t_::apps(t_::c("Eq.refl", &[1]), [ty, a])
        });
        Some(Ok(t_::apps(
            here(s, result),
            given
                .chain(r.taken.iter().map(|&j| vals[j].clone()))
                .chain(refls),
        )))
    }
}

/// A proof of `body` at `v` from `p`, one at `t`, along `h : t = v` at
/// `ty`. `body` is under a binder for the value and one for the equation.
fn along(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let to_here = t_::eq(shift(ty, 1), shift(t, 1), c::TmTree::Bound { i: 0 });
    let motive = t_::lam(ty.clone(), t_::lam(to_here, body));
    t_::apps(
        t_::c("Eq.rec", &[0, 1]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// Mark the binders that `t`, over the first `n`, names.
fn mark(t: &c::TmTree, n: usize, named: &mut [bool]) {
    let cells: Vec<_> = (0..n).map(|_| std::cell::Cell::new(false)).collect();
    map_free(t, 0, &|j, d| {
        if (j as usize) < n {
            cells[n - 1 - j as usize].set(true);
        }
        c::TmTree::Bound { i: j + d }
    });
    for (to, from) in named.iter_mut().zip(cells) {
        *to |= from.get();
    }
}

impl Smaller {
    pub(super) fn is(&self, x: t::LocalId) -> bool {
        self.local == x
    }
}

impl Recursion {
    pub(super) fn param(&self) -> usize {
        self.param
    }
}

impl PropInfo {
    /// The kernel's constructor for arm `k`.
    fn ctor(&self, k: usize) -> String {
        if self.name == OR {
            return ["Or.inl", "Or.inr"][k].to_string();
        }
        let arms = self.arms.as_ref().expect("with arms");
        format!("{}.{}", self.name, arms[k].name)
    }
}

// ---- what elaboration defines beside a proposition -----------------------

/// Binders by name, each type over those before it.
type Tele = Vec<(String, c::TmTree)>;

fn var(x: &str) -> c::TmTree {
    c::TmTree::Var { x: x.to_string() }
}

fn vars(t: &Tele) -> impl Iterator<Item = c::TmTree> + '_ {
    t.iter().map(|(x, _)| var(x))
}

/// The first `n` binders of the Pi type `t`, named `prefix0`, .., and what
/// is under them.
fn open(t: &c::TmTree, n: usize, prefix: &str) -> (Tele, c::TmTree) {
    let mut out: Tele = vec![];
    let mut names = vec![];
    let named = |t: &c::TmTree, names: &[c::TmTree]| match names {
        [] => t.clone(),
        _ => at(t, names, 0),
    };
    let mut t = t;
    while out.len() < n
        && let c::TmTree::Pi { domain, body } = t
    {
        let x = format!("${prefix}{}", out.len());
        let domain = named(domain, &names);
        names.push(var(&x));
        out.push((x, domain));
        t = body;
    }
    (out, named(t, &names))
}

/// `body` under the binders of `t`, each made by `f`. Every component is
/// walked once, however many binders there are.
fn close(
    t: &Tele,
    body: c::TmTree,
    f: impl Fn(c::TmTree, c::TmTree) -> c::TmTree,
) -> Option<c::TmTree> {
    let names: Vec<String> = t.iter().map(|(x, _)| x.clone()).collect();
    let body = binding::under(body, &names)?;
    t.iter()
        .enumerate()
        .rev()
        .try_fold(body, |b, (i, (_, ty))| {
            Some(f(binding::under(ty.clone(), &names[..i])?, b))
        })
}

fn all(t: &Tele, body: c::TmTree) -> Option<c::TmTree> {
    close(t, body, t_::pi)
}

fn fun(t: &Tele, body: c::TmTree) -> Option<c::TmTree> {
    close(t, body, t_::lam)
}

/// The pieces of a declared proposition's declaration, its binders named.
struct Family {
    levels: Vec<Level>,
    name: String,
    params: Tele,
    indices: Tele,
    ctors: Vec<(String, c::TmTree)>,
}

/// A constructor's own fields at some parameters and indices.
struct Fields {
    fields: Tele,
    /// For each self-reference: its position, its binders and the indices
    /// there.
    own: Vec<(usize, Tele, Vec<c::TmTree>)>,
}

impl Family {
    fn new(i: &Inductive) -> Family {
        let ty = t_::embed(&i.r#type);
        let (params, rest) = open(&ty, i.params as usize, "p");
        let (indices, _) = open(&rest, usize::MAX, "i");
        Family {
            levels: (0..i.level_params).map(Level::param).collect(),
            name: i.name.clone(),
            params,
            indices,
            ctors: i
                .ctors
                .iter()
                .map(|k| (k.name.clone(), t_::embed(&k.r#type)))
                .collect(),
        }
    }

    fn at(&self, indices: impl IntoIterator<Item = c::TmTree>) -> c::TmTree {
        t_::apps(
            t_::at_levels(&self.name, self.levels.clone()),
            vars(&self.params).chain(indices),
        )
    }

    /// `Π`-types of a constructor over the parameters' and indices' names.
    fn fields(&self, ctor: &c::TmTree) -> Option<Fields> {
        let mut t = ctor.clone();
        for v in vars(&self.params).chain(vars(&self.indices)) {
            let c::TmTree::Pi { body, .. } = t else {
                return None;
            };
            t = instantiate(&body, &v);
        }
        let (fields, _) = open(&t, usize::MAX, "f");
        let own = fields
            .iter()
            .enumerate()
            .filter_map(|(j, (_, ty))| {
                use_of(ty, &self.name)?;
                let (under, inner) = open(ty, usize::MAX, &format!("x{j}_"));
                let args: Vec<_> = spine(&inner).1.into_iter().cloned().collect();
                Some((j, under, args[self.params.len()..].to_vec()))
            })
            .collect();
        Some(Fields { fields, own })
    }
}

fn definition(r: &Family, name: String, ty: &c::TmTree, value: &c::TmTree) -> Option<Definition> {
    Some(Definition {
        level_params: r.levels.len() as u32,
        name,
        r#type: t_::lower_closed(ty).ok()?,
        value: t_::lower_closed(value).ok()?,
        opaque_body: false,
    })
}

/// `R.$cases`.
fn cases(r: &Family) -> Option<Definition> {
    let goal = ("$G".to_string(), c::TmTree::Sort { u: 0.into() });
    let fields: Vec<Fields> = r
        .ctors
        .iter()
        .map(|(_, ty)| r.fields(ty))
        .collect::<Option<_>>()?;
    let arms: Tele = fields
        .iter()
        .enumerate()
        .map(|(k, f)| Some((format!("$a{k}"), all(&f.fields, var("$G"))?)))
        .collect::<Option<_>>()?;
    let h: Tele = vec![("$h".into(), r.at(vars(&r.indices)))];
    // the goal, from what each arm proves at the recursor's own indices
    let from_arms = all(&arms, var("$G"))?;
    let motive = fun(&r.indices, fun(&h, from_arms.clone())?)?;
    let minors = fields
        .iter()
        .enumerate()
        .map(|(k, f)| {
            let results: Tele = f
                .own
                .iter()
                .enumerate()
                .map(|(q, (_, under, at))| {
                    let there = from_arms.subst(&indices_at(r, at));
                    Some((format!("$r{q}"), all(under, there)?))
                })
                .collect::<Option<_>>()?;
            let body = t_::apps(var(&format!("$a{k}")), vars(&f.fields));
            let all_of: Tele = [&r.indices, &f.fields, &results, &arms]
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            fun(&all_of, body)
        })
        .collect::<Option<Vec<_>>>()?;
    let value = t_::apps(
        t_::at_levels(&format!("{}.rec", r.name), r.levels.clone()),
        vars(&r.params)
            .chain([motive])
            .chain(minors)
            .chain(vars(&r.indices))
            .chain(vars(&h))
            .chain(vars(&arms)),
    );
    let binders: Tele = r
        .params
        .iter()
        .chain(&r.indices)
        .cloned()
        .chain([goal])
        .chain(arms)
        .chain(h)
        .collect();
    let [name, ..] = derived_names(&r.name);
    definition(r, name, &all(&binders, var("$G"))?, &fun(&binders, value)?)
}

/// The indices' names, each at a value.
fn indices_at(r: &Family, at: &[c::TmTree]) -> Vec<(String, c::TmTree)> {
    r.indices
        .iter()
        .map(|(x, _)| x.clone())
        .zip(at.iter().cloned())
        .collect()
}

/// The definition of a proposition's case analysis, and what recursion on
/// its proofs needs beside it, if it refers to itself: a family that also
/// holds the results of the smaller proofs, and the definitions over it.
type Derived = (Definition, Option<(Inductive, Vec<Definition>)>);

/// What stands beside the declared proposition `i` in Core: definitions,
/// and for one that refers to itself the declaration `R.$with`, which the
/// definitions after the first use. None where one of them does not lower.
pub(super) fn derived(i: &Inductive) -> Option<Derived> {
    let r = Family::new(i);
    let own_cases = cases(&r)?;
    let fields: Vec<Fields> = r
        .ctors
        .iter()
        .map(|(_, ty)| r.fields(ty))
        .collect::<Option<_>>()?;
    let named_later = |f: &Fields| {
        f.own.iter().any(|(j, ..)| {
            let x = &f.fields[*j].0;
            f.fields[j + 1..]
                .iter()
                .any(|(_, ty)| ty.any_var(&|y| y == x))
        })
    };
    // A condition that names the proof of a smaller instance has no
    // `R.$with`: that proof is another there.
    if fields.iter().all(|f| f.own.is_empty()) || fields.iter().any(named_later) {
        return Some((own_cases, None));
    }
    Some((own_cases, Some(with(&r, &fields)?)))
}

fn with(r: &Family, fields: &[Fields]) -> Option<(Inductive, Vec<Definition>)> {
    let [_, with_name, forget_name, induct_name] = derived_names(&r.name);
    let prop = c::TmTree::Sort { u: 0.into() };
    let m: Tele = vec![("$M".into(), all(&r.indices, prop.clone())?)];
    let with_at = |at: Vec<c::TmTree>| {
        t_::apps(
            t_::at_levels(&with_name, r.levels.clone()),
            vars(&r.params).chain([var("$M")]).chain(at),
        )
    };
    let said_at = |at: Vec<c::TmTree>| t_::apps(var("$M"), at);
    let own_indices = || vars(&r.indices).collect::<Vec<_>>();
    let ctor_name = |k: usize| {
        let arm = r.ctors[k].0.strip_prefix(&format!("{}.", r.name))?;
        Some(format!("{with_name}.{arm}"))
    };
    // each constructor's fields in `R.$with`: a self-reference is two
    let doubled: Vec<Tele> = fields
        .iter()
        .map(|f| {
            let mut out: Tele = vec![];
            for (j, (x, ty)) in f.fields.iter().enumerate() {
                match f.own.iter().find(|(at, ..)| *at == j) {
                    None => out.push((x.clone(), ty.clone())),
                    Some((_, under, at)) => {
                        out.push((x.clone(), all(under, with_at(at.clone()))?));
                        out.push((format!("{x}m"), all(under, said_at(at.clone()))?));
                    }
                }
            }
            Some(out)
        })
        .collect::<Option<_>>()?;
    let closed = |t: c::TmTree| t_::lower_closed(&all(&r.params, all(&m, t)?)?).ok();
    let declared = Inductive {
        group: vec![],
        level_params: r.levels.len() as u32,
        name: with_name.clone(),
        params: r.params.len() as u32 + 1,
        r#type: closed(all(&r.indices, prop)?)?,
        ctors: doubled
            .iter()
            .enumerate()
            .map(|(k, fs)| {
                Some(Ctor {
                    name: ctor_name(k)?,
                    r#type: closed(all(&r.indices, all(fs, with_at(own_indices()))?)?)?,
                })
            })
            .collect::<Option<_>>()?,
        after: None,
    };
    let with_cases = cases(&Family::new(&declared))?;
    // `R.$forget`
    let hw: Tele = vec![("$h".into(), with_at(own_indices()))];
    let minors = fields
        .iter()
        .zip(&doubled)
        .enumerate()
        .map(|(k, (f, fs))| {
            let results: Tele = f
                .own
                .iter()
                .map(|(j, under, at)| {
                    Some((format!("$r{j}"), all(under, r.at(at.iter().cloned()))?))
                })
                .collect::<Option<_>>()?;
            let made = t_::apps(
                t_::at_levels(&r.ctors[k].0, r.levels.clone()),
                vars(&r.params)
                    .chain(vars(&r.indices))
                    .chain(f.fields.iter().enumerate().map(|(j, (x, _))| {
                        match f.own.iter().any(|(at, ..)| *at == j) {
                            true => var(&format!("$r{j}")),
                            false => var(x),
                        }
                    })),
            );
            fun(&r.indices, fun(fs, fun(&results, made)?)?)
        })
        .collect::<Option<Vec<_>>>()?;
    let motive = fun(&r.indices, fun(&hw, r.at(vars(&r.indices)))?)?;
    let value = t_::apps(
        t_::at_levels(&format!("{with_name}.rec"), r.levels.clone()),
        vars(&r.params)
            .chain([var("$M"), motive])
            .chain(minors)
            .chain(vars(&r.indices))
            .chain(vars(&hw)),
    );
    let binders: Tele = [&r.params, &m, &r.indices, &hw]
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    let forget = definition(
        r,
        forget_name,
        &all(&binders, r.at(vars(&r.indices)))?,
        &fun(&binders, value)?,
    )?;
    // `R.$induct`
    let step: Tele = vec![(
        "$s".into(),
        all(&r.indices, all(&hw, said_at(own_indices()))?)?,
    )];
    let h: Tele = vec![("$h".into(), r.at(vars(&r.indices)))];
    let minors = fields
        .iter()
        .enumerate()
        .map(|(k, f)| {
            let results: Tele = f
                .own
                .iter()
                .map(|(j, under, at)| Some((format!("$r{j}"), all(under, with_at(at.clone()))?)))
                .collect::<Option<_>>()?;
            let mut args = vec![];
            for (j, (x, _)) in f.fields.iter().enumerate() {
                match f.own.iter().find(|(at, ..)| *at == j) {
                    None => args.push(var(x)),
                    Some((_, under, at)) => {
                        let result = var(&format!("$r{j}"));
                        let there = t_::apps(result.clone(), vars(under));
                        args.push(result);
                        args.push(fun(
                            under,
                            t_::app(t_::apps(var("$s"), at.iter().cloned()), there),
                        )?);
                    }
                }
            }
            let made = t_::apps(
                t_::at_levels(&ctor_name(k)?, r.levels.clone()),
                vars(&r.params)
                    .chain([var("$M")])
                    .chain(vars(&r.indices))
                    .chain(args),
            );
            fun(&r.indices, fun(&f.fields, fun(&results, made)?)?)
        })
        .collect::<Option<Vec<_>>>()?;
    let motive = fun(&r.indices, fun(&h, with_at(own_indices()))?)?;
    let there = t_::apps(
        t_::at_levels(&format!("{}.rec", r.name), r.levels.clone()),
        vars(&r.params)
            .chain([motive])
            .chain(minors)
            .chain(vars(&r.indices))
            .chain(vars(&h)),
    );
    let value = t_::app(t_::apps(var("$s"), vars(&r.indices)), there);
    let binders: Tele = [&r.params, &m, &step, &r.indices, &h]
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    let induct = definition(
        r,
        induct_name,
        &all(&binders, said_at(own_indices()))?,
        &fun(&binders, value)?,
    )?;
    Some((declared, vec![with_cases, forget, induct]))
}
