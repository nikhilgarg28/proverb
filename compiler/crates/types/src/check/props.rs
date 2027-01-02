//! Declared propositions (`logic.prop.decl`): their arms, the proofs built
//! from an arm, and the patterns that take a proof apart.

use super::{Cx, Exp, Fcx, FnResult, Reason, Why, exprs, first_expr, is_pattern, proposition_of};
use super::{and_list, item_scope, unparen};
use crate::codes;
use crate::items::{ArmSig, Mode, PropSig, condition_parts, last_segment, written_arms};
use crate::ty::{Kind, Store, Ty};
use proverb_resolve::{Def, ItemId, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The declaration whose arms are being checked.
#[derive(Clone, Copy)]
pub(super) struct Declaring<'r> {
    prop: ItemId,
    arm: &'r str,
}

/// Type-check the arms of a declared proposition (`logic.prop.decl`): each
/// condition is a proposition over the parameters and the arm's witnesses.
pub(crate) fn check_prop(cx: &Cx<'_>, id: ItemId) -> FnResult {
    let item = cx.reader.resolved().world.item(id);
    let Some(sig) = cx.sigs.props.get(&id) else {
        return FnResult::default();
    };
    let Some(arms) = &sig.arms else {
        return FnResult::default();
    };
    let scope = crate::items::FnSig {
        generics: sig.generics.clone(),
        bounds: sig.bounds.clone(),
        equalities: sig.equalities.clone(),
        logic: true,
        ..item_scope(item, sig.result)
    };
    let mut fcx = Fcx::new(cx, &scope);
    fcx.bind_indices(&sig.params);
    let decl = cx.reader.node(item.file, item.node);
    for (arm, declared) in written_arms(decl).zip(arms) {
        fcx.bind_indices(&declared.witnesses);
        fcx.declaring = Some(Declaring {
            prop: id,
            arm: &declared.name,
        });
        fcx.self_references(id, arm);
        if let Some(params) = arm.child(K::Params) {
            for p in params.children().filter(|p| p.kind() == K::Param) {
                if let Some(ty) = p.children().find(|c| crate::items::is_type_node(c.kind())) {
                    fcx.propositions(ty);
                }
            }
        }
        if let Some(block) = arm.child(K::Block) {
            let prop = fcx.mk(Kind::Prop);
            fcx.logical(|s| {
                let why = s.why(
                    declared.span,
                    Reason::Said("an arm's condition is a proposition"),
                );
                s.body(block, prop, why);
            });
        }
    }
    let mut result = fcx.finish();
    result.logical = result.body.take();
    result.locals.clear();
    result
}

impl<'r> Fcx<'_, 'r> {
    /// The declared proposition a name is, if it is one.
    pub(super) fn prop_of(&self, def: Option<Def>) -> Option<(ItemId, &'r PropSig)> {
        match def {
            Some(Def::Item(id)) if self.cx.reader.item(id).kind == ItemKind::Prop => {
                Some((id, self.cx.sigs.props.get(&id)?))
            }
            _ => None,
        }
    }

    /// The arm of a declared proposition a path or a pattern names.
    fn arm_of(&self, def: Option<Def>) -> Option<(ItemId, usize)> {
        match def {
            Some(Def::Variant(id, i)) if self.cx.reader.item(id).kind == ItemKind::Prop => {
                Some((id, i as usize))
            }
            _ => None,
        }
    }

    /// `P<A>(e, ..)`, at `path` with the arguments `args`: a declared
    /// proposition at its type arguments, written or inferred, and its
    /// value arguments, each a term of its parameter's type.
    pub(super) fn apply_prop(
        &mut self,
        n: Node<'r>,
        path: Node<'r>,
        prop: ItemId,
        args: &[Node<'r>],
    ) {
        let sig = &self.cx.sigs.props[&prop];
        let file = self.cx.reader.item(prop).file;
        let types = self.prop_types(path, prop, sig);
        let name = &self.cx.reader.item(prop).name;
        if args.len() != sig.params.len() {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "the proposition `{name}` takes {} argument{}, and {} {} given",
                    sig.params.len(),
                    if sig.params.len() == 1 { "" } else { "s" },
                    args.len(),
                    if args.len() == 1 { "is" } else { "are" }
                ),
                n.span(),
                format!("{} given", args.len()),
            ));
        }
        for (i, &arg) in args.iter().enumerate() {
            let exp = sig.params.get(i).map(|p| Exp {
                ty: self.tys.subst(p.ty, &types),
                why: Some(Why {
                    file,
                    span: self.cx.reader.node(file, p.decl).span(),
                    reason: Reason::Param(&p.name),
                }),
            });
            self.logical(|s| s.check(arg, exp.as_ref()));
        }
        if (self.cx.locals && !sig.generics.is_empty()) || !sig.bounds.is_empty() {
            self.prop_types.push((n.index(), prop, types));
        }
    }

    /// The interfaces of a proposition's bounds are parameters of the
    /// inductive family (`core.decl.prop`). Resolve them once, with the
    /// same evidence as a logic call, after argument types have settled.
    pub(super) fn proposition_evidence(
        &mut self,
        node: u32,
        prop: ItemId,
        types: &[Ty],
        implementations: &mut Vec<crate::items::ImplId>,
    ) -> Vec<super::CallImpl> {
        use crate::queries::CallEvidence;
        let sig = &self.cx.sigs.props[&prop];
        if sig.bounds.is_empty() || types.len() != sig.generics.len() {
            return vec![];
        }
        let span = self.cx.reader.node(self.file, node).span();
        let mut required = Vec::with_capacity(sig.bounds.len());
        for b in &sig.bounds {
            let receiver = self.tys.subst(b.receiver, types);
            let arguments = b
                .arguments
                .iter()
                .map(|arg| {
                    let ty = self.tys.subst(*arg, types);
                    self.resolved_type(ty)
                })
                .collect();
            required.push(crate::items::TraitApplication {
                interface: b.interface,
                receiver,
                arguments,
            });
        }
        let of = self.cx.reader.item(prop);
        let result = crate::queries::parameter_requirements(
            &self.cx.reader,
            self.cx.sigs,
            &self.tys,
            &self.f,
            (of.file, &sig.generics),
            types,
            &required,
        );
        let picked = match result {
            Ok(CallEvidence::Missing(failure)) => {
                let called = crate::items::FnSig {
                    generics: sig.generics.clone(),
                    bounds: sig.bounds.clone(),
                    equalities: sig.equalities.clone(),
                    logic: true,
                    ..item_scope(of, sig.result)
                };
                self.missing_requirement(span, &called, types, &required, failure);
                return vec![];
            }
            Ok(CallEvidence::Satisfied(_, picked)) => Some(picked),
            Err(_) => self.direct_evidence(&required, 0),
        };
        let Some(found) = picked.and_then(|p| self.call_impls(&required, &p, 0)) else {
            self.report(Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("the bounds of `{}` are not satisfied", of.name),
                span,
                "the required implementation is missing",
            ));
            return vec![];
        };
        crate::record::record(crate::record::Dep::Derived(4));
        if self.cx.impl_conditions {
            self.impl_conditions(span, &found);
        }
        self.check_associated_equalities(span, &of.name, &sig.equalities, types);
        if self.cx.locals {
            for c in &found {
                c.collect_impls(implementations);
            }
        }
        found
    }

    /// The type arguments of the proposition `prop` named by `path`: those
    /// written, or fresh ones. A self-reference takes the declaration's own
    /// parameters (`logic.prop.decl.uniform`).
    fn prop_types(&mut self, path: Node<'r>, prop: ItemId, sig: &PropSig) -> Vec<Ty> {
        let written: Option<Vec<Node<'r>>> = path
            .children()
            .filter(|c| c.kind() == K::PathSeg)
            .last()
            .and_then(|seg| seg.child(K::GenericArgs))
            .map(|g| g.children().filter(|c| !c.is_token()).collect());
        let own = self.declaring.filter(|d| d.prop == prop);
        let name = &self.cx.reader.item(prop).name;
        let Some(written) = written else {
            return match own {
                Some(_) => (0..sig.generics.len() as u32)
                    .map(|i| self.mk(Kind::Param(i)))
                    .collect(),
                None => self.fresh_args(sig.generics.len()),
            };
        };
        let mut types: Vec<Ty> = written.iter().map(|&t| self.lower(t)).collect();
        if types.len() != sig.generics.len() {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "the proposition `{name}` takes {} type argument{}, and {} {} given",
                    sig.generics.len(),
                    if sig.generics.len() == 1 { "" } else { "s" },
                    types.len(),
                    if types.len() == 1 { "is" } else { "are" }
                ),
                path.span(),
                format!("{} given", types.len()),
            ));
            types.truncate(sig.generics.len());
            while types.len() < sig.generics.len() {
                types.push(self.error_ty());
            }
        }
        if let Some(d) = own {
            for (i, (&t, g)) in types.iter().zip(&sig.generics).enumerate() {
                if !matches!(self.kind(t), Kind::Param(p) if p as usize == i)
                    && !matches!(self.kind(t), Kind::Error)
                {
                    self.report(
                        Diagnostic::new(
                            codes::RECURSIVE_LOGICAL,
                            format!(
                                "`{name}` must be applied to its own type parameter `{}` in the condition of `{name}::{}`",
                                g.name, d.arm
                            ),
                            written[i].span(),
                            "another type here",
                        )
                        .note("a proposition refers to itself at the type parameters it was declared with"),
                    );
                    return (0..sig.generics.len() as u32)
                        .map(|i| self.mk(Kind::Param(i)))
                        .collect();
                }
            }
        }
        types
    }

    /// `P::Arm(e, ..) @ h` and `P::Arm(e, ..) @ (h1, .., hn)`
    /// (`logic.prop.build`): a proof of `P` from the arm's witnesses and
    /// the proof of its condition, or one proof for each of its parts.
    pub(super) fn build_proof(&mut self, n: Node<'r>) -> Ty {
        let proof = self.mk(Kind::Proof);
        let Some(built) = first_expr(n) else {
            return proof;
        };
        let (path, args) = match built.kind() {
            K::CallExpr => (
                first_expr(built).unwrap_or(built),
                built
                    .child(K::Args)
                    .map(|a| a.children().filter(|c| !c.is_token()).collect())
                    .unwrap_or_default(),
            ),
            _ => (built, Vec::new()),
        };
        let def = last_segment(path).and_then(|t| self.cx.reader.def(self.file, t.index()));
        let Some((prop, i)) = self.arm_of(def) else {
            self.check(built, None);
            // a name that means nothing here is reported already
            if matches!(def, None | Some(Def::Unresolved)) {
                return proof;
            }
            self.report(Diagnostic::new(
                codes::MISMATCH,
                "`@` builds a proof from an arm of a proposition",
                built.span(),
                "not an arm of a proposition",
            ));
            return proof;
        };
        let sig = &self.cx.sigs.props[&prop];
        let Some(arm) = sig.arms.as_ref().and_then(|a| a.get(i)) else {
            return proof;
        };
        // `@ h` names a proof
        if let Some(h) = n
            .children()
            .skip_while(|c| c.kind() != K::At)
            .find(|c| c.kind() == K::Ident)
            && let Some(Def::Local(l)) = self.cx.reader.def(self.file, h.index())
            && let Some(found) = self.locals.get(&l.decl).map(|l| l.ty)
        {
            let exp = Exp {
                ty: proof,
                why: self.why(h.span(), Reason::Said("a proof of the arm's condition")),
            };
            self.expect(h, found, Some(&exp));
        }
        let given: Vec<Node<'r>> = match n.child(K::Args) {
            Some(list) => list.children().filter(|c| !c.is_token()).collect(),
            None => Vec::new(),
        };
        let types = self.arm_witnesses(built, prop, arm, &args);
        self.logical(|s| {
            for (i, &h) in given.iter().enumerate() {
                if h.kind() == K::ClosureExpr
                    && given.len() == arm.parts
                    && let Some(domains) = arm.domains.get(i)
                {
                    s.proof_domains = domains.iter().map(|&t| s.tys.subst(t, &types)).collect();
                }
                let exp = Exp {
                    ty: proof,
                    why: s.why(h.span(), Reason::Said("a proof of a part of the condition")),
                };
                s.check(h, Some(&exp));
            }
        });
        if given.len() > 1 && given.len() != arm.parts {
            let at = n.child(K::Args).map_or(n.span(), |a| a.span());
            self.wrong_parts(&arm.name, arm.parts, given.len(), "proof", at);
        }
        proof
    }

    /// The witnesses `args` of the arm `arm` of `prop`, built at `built`.
    fn arm_witnesses(
        &mut self,
        built: Node<'r>,
        prop: ItemId,
        arm: &ArmSig,
        args: &[Node<'r>],
    ) -> Vec<Ty> {
        let types = self.fresh_args(self.cx.sigs.props[&prop].generics.len());
        let witnesses: Vec<Ty> = arm
            .witnesses
            .iter()
            .map(|w| self.tys.subst(w.ty, &types))
            .collect();
        let item = self.cx.reader.item(prop);
        let what = format!("the arm `{}::{}`", item.name, arm.name);
        let decl = Some((item.file, arm.span));
        self.logical(|s| s.payload_args(built, args, &witnesses, &what, decl));
        types
    }

    /// `P::Arm` or `P::Arm(e, ..)` at `built`, with no `@` after it: the
    /// proof of the arm's condition is always written (`logic.prop.build`).
    /// `None` where `def` is no arm of a proposition.
    pub(super) fn arm_without_proof(
        &mut self,
        built: Node<'r>,
        def: Option<Def>,
        args: &[Node<'r>],
    ) -> Option<Ty> {
        let (prop, i) = self.arm_of(def)?;
        let arm = self.cx.sigs.props.get(&prop)?.arms.as_ref()?.get(i)?;
        self.arm_witnesses(built, prop, arm, args);
        let name = format!("{}::{}", self.cx.reader.item(prop).name, arm.name);
        let shown = if arm.witnesses.is_empty() {
            name.clone()
        } else {
            format!("{name}(..)")
        };
        self.report(
            Diagnostic::new(
                codes::PROOF_PARTS,
                format!("`{name}` needs a proof of its condition"),
                built.span(),
                "no proof is given after this",
            )
            .note("an arm of a proposition is written with `@` and a proof of its condition")
            .help(format!(
                "write `{shown} @ h`, where `h` proves the condition, or `{shown} @ _` to have the proof found"
            )),
        );
        Some(self.mk(Kind::Proof))
    }

    /// Two or more proofs, or names, for an arm with another number of
    /// parts (`logic.prop.build.parts`, `logic.prop.match.parts`).
    fn wrong_parts(&mut self, arm: &str, parts: usize, given: usize, noun: &str, at: Span) {
        let help = if parts == 1 {
            format!("write `@ h`, one {noun} for the whole condition")
        } else {
            format!("write `@ (..)` with {parts} {noun}s, or `@ h` for the whole condition")
        };
        self.report(
            Diagnostic::new(
                codes::PROOF_PARTS,
                format!(
                    "`{arm}` has {parts} part{}, and {given} {noun}s are given",
                    if parts == 1 { "" } else { "s" }
                ),
                at,
                format!("{given} {noun}s"),
            )
            .note("the parts of an arm are what the condition that ends it joins with `&&`")
            .help(help),
        );
    }

    /// `P::Arm(w, ..) @ h` and `P::Arm(w, ..) @ (h1, .., hn)` against a
    /// proof (`logic.prop.match`): the witnesses, and the proof of the
    /// condition or of each part. `false` where `p` names no arm of a
    /// proposition.
    pub(super) fn proof_pattern(&mut self, p: Node<'r>, ty: Ty) -> bool {
        let (arm, names): (Node<'r>, Vec<Node<'r>>) = match p.kind() {
            K::WitnessPat => {
                let Some(arm) = p.children().find(|c| is_pattern(c.kind())) else {
                    return false;
                };
                let names = p
                    .children()
                    .skip_while(|c| c.kind() != K::At)
                    .filter(|c| matches!(c.kind(), K::Ident | K::Underscore))
                    .collect();
                (arm, names)
            }
            K::BindPat => {
                let mut subs = p.children().filter(|c| is_pattern(c.kind()));
                let (Some(arm), Some(h)) = (subs.next(), subs.next()) else {
                    return false;
                };
                (arm, vec![h.child(K::Ident).unwrap_or(h)])
            }
            _ => (p, Vec::new()),
        };
        let Some((prop, i)) = self.arm_of(self.pattern_def(arm)) else {
            return false;
        };
        let sig = &self.cx.sigs.props[&prop];
        let item = self.cx.reader.item(prop);
        let proof = self.mk(Kind::Proof);
        let exp = Exp { ty, why: None };
        self.expect(p, proof, Some(&exp));
        let Some(declared) = sig.arms.as_ref().and_then(|a| a.get(i)) else {
            return true;
        };
        let types = match self.matched.and_then(|e| self.proved(e)) {
            Some((of, types)) if of == prop => types,
            Some((of, _)) => {
                let of = &self.cx.reader.item(of).name;
                self.report(Diagnostic::new(
                    codes::MISMATCH,
                    format!("an arm of `{}`, where the proof is of `{of}`", item.name),
                    p.span(),
                    format!("not an arm of `{of}`"),
                ));
                self.fresh_args(sig.generics.len())
            }
            None => self.fresh_args(sig.generics.len()),
        };
        let subs: Vec<Node<'r>> = if matches!(arm.kind(), K::TupleStructPat) {
            arm.children().filter(|c| is_pattern(c.kind())).collect()
        } else {
            Vec::new()
        };
        if subs.len() != declared.witnesses.len() {
            self.report(Diagnostic::new(
                codes::WRONG_COUNT,
                format!(
                    "the arm `{}::{}` has {} witness{}, and the pattern has {}",
                    item.name,
                    declared.name,
                    declared.witnesses.len(),
                    if declared.witnesses.len() == 1 {
                        ""
                    } else {
                        "es"
                    },
                    subs.len()
                ),
                arm.span(),
                format!("{} here", subs.len()),
            ));
        }
        for (s, w) in subs.iter().zip(&declared.witnesses) {
            let ty = self.tys.subst(w.ty, &types);
            self.pattern(*s, ty, Mode::Val);
        }
        for h in names.iter().filter(|h| h.kind() == K::Ident) {
            self.bind(*h, proof, false, Mode::Val);
        }
        if names.len() > 1 && names.len() != declared.parts {
            let at = Span::new(names[0].span().start, names[names.len() - 1].span().end);
            self.wrong_parts(&declared.name, declared.parts, names.len(), "name", at);
        }
        true
    }

    /// What the last name of the path a pattern starts with is.
    fn pattern_def(&self, p: Node<'r>) -> Option<Def> {
        let name = p
            .children()
            .take_while(|c| !matches!(c.kind(), K::LParen | K::LBrace))
            .filter(|c| c.kind() == K::Ident)
            .last()?;
        self.cx.reader.def(self.file, name.index())
    }

    /// The declared proposition the proof `e` is stated to prove, with its
    /// type arguments, where `e` is a name whose `@(..)` is written.
    fn proved(&mut self, e: Node<'r>) -> Option<(ItemId, Vec<Ty>)> {
        let stated = self.stated_proposition(e)?;
        let p = match stated.child(K::PathType) {
            Some(path) => path,
            None => unparen(proposition_of(&self.cx.reader, self.file, stated)?),
        };
        let path = if p.kind() == K::CallExpr {
            first_expr(p)?
        } else {
            p
        };
        let def = last_segment(path).and_then(|t| self.cx.reader.def(self.file, t.index()));
        let (prop, sig) = self.prop_of(def)?;
        // its own errors are reported where it is written
        let reported = self.diags.len();
        let types = self.prop_types(path, prop, sig);
        self.diags.truncate(reported);
        Some((prop, types))
    }

    /// The arms of a `match` on a proof (`logic.prop.match`): one for each
    /// way the proposition is proved.
    pub(super) fn check_proof_arms(&mut self, n: Node<'r>, arms: &[Node<'r>]) {
        // an arm of another proposition has its own error, and says nothing
        // about which arms are left
        let named: Vec<ItemId> = arms
            .iter()
            .filter_map(|arm| arm.children().find(|c| is_pattern(c.kind())))
            .filter_map(|p| self.arm_of(self.pattern_def(arm_pattern(p))))
            .map(|(of, _)| of)
            .collect();
        if named.iter().any(|of| *of != named[0]) {
            return;
        }
        let prop = named.first().copied();
        let mut seen: Vec<usize> = Vec::new();
        let mut rest = false;
        for arm in arms {
            let Some(p) = arm.children().find(|c| is_pattern(c.kind())) else {
                continue;
            };
            let covered = match self.arm_of(self.pattern_def(arm_pattern(p))) {
                Some((_, i)) => {
                    seen.contains(&i) || {
                        if arm.child(K::If).is_none() {
                            seen.push(i);
                        }
                        false
                    }
                }
                None => false,
            };
            if rest || covered {
                self.unreachable(p, "arm");
            }
            rest |= matches!(p.kind(), K::WildPat | K::IdentPat)
                && self.arm_of(self.pattern_def(p)).is_none();
        }
        let Some(prop) = prop.filter(|_| !rest) else {
            return;
        };
        let name = &self.cx.reader.item(prop).name;
        let missing: Vec<String> = self.cx.sigs.props[&prop]
            .arms
            .iter()
            .flatten()
            .enumerate()
            .filter(|(i, _)| !seen.contains(i))
            .map(|(_, a)| format!("{name}::{}", a.name))
            .collect();
        self.missing_arms(
            n.children().next().map_or(n.span(), |m| m.span()),
            name,
            &missing,
        );
    }

    /// Whether the pattern `p` takes a proof apart.
    pub(super) fn takes_proof(&self, p: Node<'r>) -> bool {
        self.arm_of(self.pattern_def(arm_pattern(p))).is_some()
    }

    /// Whether the pattern `p` takes a proof apart at an arm with witnesses.
    pub(super) fn takes_witness(&self, p: Node<'r>) -> bool {
        self.arm_of(self.pattern_def(arm_pattern(p)))
            .and_then(|(prop, i)| self.cx.sigs.props[&prop].arms.as_ref()?.get(i))
            .is_some_and(|arm| !arm.witnesses.is_empty())
    }

    /// `let P::Arm(..) @ h = e;`: `P` has no other arm.
    pub(super) fn only_arm(&mut self, p: Node<'r>) {
        let Some((prop, i)) = self.arm_of(self.pattern_def(arm_pattern(p))) else {
            return;
        };
        let name = &self.cx.reader.item(prop).name;
        let missing: Vec<String> = self.cx.sigs.props[&prop]
            .arms
            .iter()
            .flatten()
            .enumerate()
            .filter(|&(j, _)| j != i)
            .map(|(_, a)| format!("{name}::{}", a.name))
            .collect();
        self.missing_arms(p.span(), name, &missing);
    }

    fn missing_arms(&mut self, at: Span, prop: &str, missing: &[String]) {
        if missing.is_empty() {
            return;
        }
        self.report(
            Diagnostic::new(
                codes::NOT_EXHAUSTIVE,
                format!(
                    "{} {} not matched here",
                    and_list(missing),
                    if missing.len() == 1 { "is" } else { "are" }
                ),
                at,
                format!("another way to prove `{prop}` is left out"),
            )
            .help("give an arm of a `match` for each way the proposition is proved"),
        );
    }

    /// A `match` or `let` on a proof gives a proof
    /// (`logic.prop.match.proof`): `at` is a value.
    pub(super) fn proof_gives_value(&mut self, at: Span, ty: Ty) {
        if matches!(
            self.kind(ty),
            Kind::Proof | Kind::Never | Kind::Error | Kind::Var(_)
        ) {
            return;
        }
        let shown = self.show(ty);
        self.report(
            Diagnostic::new(
                codes::WITNESS_ESCAPES,
                "a match on a proof must produce a proof",
                at,
                format!("this is a `{shown}`"),
            )
            .note("two proofs of one proposition are the same, so a value cannot depend on which one is given")
            .help("compute the value separately and use the witness in a `logic fn` that returns a proof"),
        );
    }

    /// The places an arm of `prop` names the proposition itself, held to
    /// `logic.prop.decl.recursive`.
    fn self_references(&mut self, prop: ItemId, arm: Node<'r>) {
        for p in arm
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|p| p.kind() == K::Param)
        {
            if let Some(at) = self.mention(prop, p) {
                let name = p.child(K::Ident).map_or("", |n| n.text(self.text));
                self.misplaced(at, &format!("in the type of the witness `{name}`"), "");
            }
        }
        let Some(block) = arm.child(K::Block) else {
            return;
        };
        let parts = condition_parts(arm, self.text);
        let last = block.children().filter(|c| !c.is_token()).last();
        for s in block.children().filter(|c| !c.is_token()) {
            if Some(s.index()) != last.map(|l| l.index())
                && let Some(at) = self.mention(prop, s)
            {
                self.misplaced(
                    at,
                    "before the last expression",
                    "write the condition out as a part of the last expression",
                );
            }
        }
        for part in parts {
            self.part_references(prop, part);
        }
    }

    /// One part: the proposition is the whole of it, under `forall` and the
    /// right of `==>`, or is not in it.
    fn part_references(&mut self, prop: ItemId, part: Node<'r>) {
        let mut at = part;
        loop {
            let next = match at.kind() {
                K::NamedCond => first_expr(at),
                K::QuantExpr if at.child(K::Exists).is_none() => {
                    if let Some(params) = at.child(K::Params)
                        && let Some(m) = self.mention(prop, params)
                    {
                        return self.misplaced(m, "in the type of a `forall`'s variable", "");
                    }
                    first_expr(at)
                }
                K::BinExpr if crate::items::operator(at, self.text) == "==>" => {
                    let sides = exprs(at);
                    if let Some(&left) = sides.first()
                        && let Some(m) = self.mention(prop, left)
                    {
                        return self.misplaced(
                            m,
                            "on the left of `==>`",
                            "a proposition cannot be proved from an assumption about itself",
                        );
                    }
                    sides.get(1).copied()
                }
                _ => break,
            };
            match next {
                Some(n) => at = n,
                None => return,
            }
        }
        // the self-reference: its arguments do not name the proposition
        let (callee, inside) = match at.kind() {
            K::CallExpr => (first_expr(at), at.child(K::Args)),
            K::PathExpr => (Some(at), None),
            _ => (None, None),
        };
        let named = callee
            .filter(|c| c.kind() == K::PathExpr)
            .and_then(last_segment)
            .and_then(|t| self.cx.reader.def(self.file, t.index()));
        if named == Some(Def::Item(prop)) {
            if let Some(m) = inside.and_then(|a| self.mention(prop, a)) {
                self.misplaced(m, "in its own arguments", "");
            }
            return;
        }
        let Some(m) = self.mention(prop, at) else {
            return;
        };
        // the outermost form around it says what is wrong
        let (place, help) = match at.kind() {
            K::ParenExpr => (
                "inside a parenthesized part".to_string(),
                "remove the parentheses, so that each side of `&&` is a part of its own",
            ),
            K::PrefixExpr => (
                "under `!`".to_string(),
                "a proposition cannot be proved from its own negation",
            ),
            K::QuantExpr => (
                "under `exists`".to_string(),
                "make the variable a witness of the arm, `Name(x: T) => { .. }`",
            ),
            K::IfExpr => ("in an `if`".to_string(), "write an arm for each branch"),
            K::MatchExpr => ("in a `match`".to_string(), "write an arm for each case"),
            K::CallExpr | K::MethodCall => {
                let f = callee
                    .and_then(last_segment)
                    .map_or("a call", |t| t.text(self.text));
                (
                    format!("in an argument of `{f}`"),
                    "write the condition out as a part of its own",
                )
            }
            K::BinExpr => match crate::items::operator(at, self.text) {
                "||" => (
                    "under `||`".to_string(),
                    "write an arm for each side of the `||`",
                ),
                op => (format!("under `{op}`"), "make it a part of its own"),
            },
            _ => ("here".to_string(), "make it a part of its own"),
        };
        self.misplaced(m, &place, help);
    }

    fn misplaced(&mut self, at: Node<'r>, place: &str, help: &str) {
        let Some(d) = self.declaring else {
            return;
        };
        let name = &self.cx.reader.item(d.prop).name;
        let of = if place.starts_with("in the type of the witness") {
            format!("{place} of `{name}::{}`", d.arm)
        } else {
            format!("{place} in the condition of `{name}::{}`", d.arm)
        };
        let mut report = Diagnostic::new(
            codes::RECURSIVE_LOGICAL,
            format!("`{name}` cannot appear {of}"),
            at.span(),
            "the proposition refers to itself here",
        )
        .note("a proposition refers to itself only as a whole part of an arm's condition, one side of its `&&`, or as what a `forall` or `==>` that is such a part ends in");
        if !help.is_empty() {
            report = report.help(help);
        }
        self.report(report);
    }

    /// The first name in `n` that is the proposition `prop`.
    fn mention(&self, prop: ItemId, n: Node<'r>) -> Option<Node<'r>> {
        if n.is_token() {
            return (n.kind() == K::Ident
                && self.cx.reader.def(self.file, n.index()) == Some(Def::Item(prop)))
            .then_some(n);
        }
        n.children().find_map(|c| self.mention(prop, c))
    }
}

/// The part of a pattern that names an arm, without the names of its proofs.
fn arm_pattern(p: Node<'_>) -> Node<'_> {
    match p.kind() {
        K::WitnessPat | K::BindPat => p.children().find(|c| is_pattern(c.kind())).unwrap_or(p),
        _ => p,
    }
}
