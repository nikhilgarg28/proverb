//! Proof strategies (`logic.prove.strategy`, RFC 0101): what may follow
//! `by`, a proof or a function `Goal -> Option<Proof>`, and `names!`.
//!
//! The type of the expression alone tells the two apart. Running a
//! strategy, and what it may read, are elaboration's.

use super::{
    Exp, Fcx, Method, OpenHole, Reason, VarKind, exprs, last_segment, segments, std_name, unparen,
};
use crate::FnId;
use crate::Mode;
use crate::codes;
use crate::items::ImplId;
use crate::ty::{IntTy, Kind, Ty};
use proverb_resolve::{Def, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The most names one `names!` holds (`logic.strategy.names`).
const MOST_NAMES: usize = 32;

/// What an expression after `by` is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Evidence {
    Proof,
    Strategy,
}

/// Whether `n` is `prove!(_)`, a proof of what is due where it stands
/// (`logic.prove.due`).
pub(crate) fn proves_due(n: Node<'_>) -> bool {
    n.kind() == K::ProveExpr
        && exprs(n)
            .first()
            .is_some_and(|p| unparen(*p).kind() == K::Hole)
}

impl<'r> Fcx<'_, 'r> {
    /// `e` of `by e`: a proof, or a strategy.
    pub(super) fn evidence(&mut self, e: Node<'r>) -> Evidence {
        let ty = match e.kind() {
            // the proof that is found, as without `by`
            K::Hole => self.mk(Kind::Proof),
            _ => self.fresh(VarKind::Evidence),
        };
        let exp = Exp {
            ty,
            why: self.why(e.span(), Reason::Said("`by` gives a proof")),
        };
        let found = self.logical(|s| s.check(e, Some(&exp)));
        let found = self.shallow(found);
        let proof = self.mk(Kind::Proof);
        match self.kind(found) {
            // An expression of any type its place asks for is a proof.
            Kind::Var(_) if self.unify(found, proof) => {}
            Kind::Proof | Kind::Unknown | Kind::Error | Kind::Never => {}
            Kind::Arrow(from, to) if self.is_std_type(from, "proof.goal") => {
                self.strategy_result(e, to);
                return Evidence::Strategy;
            }
            _ => {
                let shown = self.show(found);
                self.report(
                    Diagnostic::new(
                        codes::MISMATCH,
                        "expected a proof or a strategy after `by`",
                        e.span(),
                        format!("this is `{shown}`"),
                    )
                    .help("write a proof, or a function from `Goal` to `Option<Proof>`"),
                );
            }
        }
        Evidence::Proof
    }

    /// Whether `t` is what `by` asks for, not yet known to be a proof or a
    /// strategy.
    pub(super) fn asks_for_evidence(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        matches!(self.kind(t), Kind::Var(v) if self.vars[v as usize].kind == VarKind::Evidence)
    }

    /// The result type of a strategy, `Option<Proof>`.
    fn strategy_result(&mut self, e: Node<'r>, found: Ty) {
        let std = self.cx.reader.std();
        let (Some(option), Some(proof)) = (std.lang_item("option"), std.lang_item("proof.proof"))
        else {
            return;
        };
        let none = self.tys.mk_list(&[]);
        let proof = self.mk(Kind::Adt(proof, none));
        let of = self.tys.mk_list(&[proof]);
        let want = self.mk(Kind::Adt(option, of));
        if self.unify(found, want) {
            return;
        }
        let shown = self.show(found);
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                "a strategy returns `Option<Proof>`",
                e.span(),
                format!("this returns `{shown}`"),
            )
            .help("end with a step that finishes the goal, such as `.check()` or `.linear()`"),
        );
    }

    fn is_std_type(&mut self, t: Ty, lang: &str) -> bool {
        let t = self.shallow(t);
        matches!(self.kind(t), Kind::Adt(id, _) if self.cx.reader.is_lang(id, lang))
    }

    /// A closure after `by`. One whose only parameter is written `g: Goal`
    /// is a strategy, unless its body is a proof: then it proves a
    /// `forall` over goals, as any other closure proves its own.
    pub(super) fn evidence_closure(&mut self, n: Node<'r>, exp: &Exp<'r>) -> Ty {
        let ty = match self.goal_parameter(n) {
            None => self.proof_closure(n),
            Some(goal) => {
                let body = self.fresh(VarKind::Evidence);
                let arrow = self.mk(Kind::Arrow(goal, body));
                let expected = Exp {
                    ty: arrow,
                    why: exp.why.clone(),
                };
                let was = std::mem::replace(&mut self.names_allowed, true);
                self.logic_closure(n, Some(&expected));
                self.names_allowed = was;
                let body = self.shallow(body);
                let proof = self.mk(Kind::Proof);
                match self.kind(body) {
                    Kind::Proof => proof,
                    Kind::Var(_) => {
                        self.unify(body, proof);
                        proof
                    }
                    _ => arrow,
                }
            }
        };
        self.unify(exp.ty, ty);
        ty
    }

    /// The type of a closure's only parameter, when it is written `Goal`.
    fn goal_parameter(&mut self, n: Node<'r>) -> Option<Ty> {
        let params = n.child(K::Params)?;
        let mut params = params.children().filter(|c| c.kind() == K::ClosureParam);
        let (Some(only), None) = (params.next(), params.next()) else {
            return None;
        };
        let written = only
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))?;
        let last = last_segment(written)?;
        let Some(Def::Item(id)) = self.cx.reader.def(self.file, last.index()) else {
            return None;
        };
        if !self.cx.reader.is_lang(id, "proof.goal") {
            return None;
        }
        let none = self.tys.mk_list(&[]);
        Some(self.mk(Kind::Adt(id, none)))
    }

    /// `prove!(_) by e` (`logic.prove.due`), against what is expected
    /// where it stands.
    pub(super) fn due_proof(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let parts = exprs(n);
        let by = parts.get(1).filter(|by| by.kind() != K::Hole);
        let proof = self.mk(Kind::Proof);
        let Some(&by) = by else {
            self.report(
                Diagnostic::new(
                    codes::HOLE_NOT_PROOF,
                    "`prove!(_)` asks for nothing more than `_`",
                    n.span(),
                    "nothing says how to prove what is due here",
                )
                .fix("write `_`", n.span(), "_"),
            );
            return proof;
        };
        let ty = match exp.map(|e| self.shallow(e.ty)) {
            None => {
                self.nothing_due(n.span());
                proof
            }
            Some(t) if self.asks_for_evidence(t) => {
                self.unify(t, proof);
                proof
            }
            Some(t) => {
                self.open_holes.push(OpenHole {
                    span: n.span(),
                    ty: t,
                    prove: true,
                });
                t
            }
        };
        self.evidence(by);
        ty
    }

    /// `prove!(_)` where no proof is expected (`logic.prove.due`).
    pub(super) fn nothing_due(&mut self, span: Span) {
        self.report(
            Diagnostic::new(
                codes::HOLE_NOT_PROOF,
                "no proof is due here",
                span,
                "nothing says what this proves",
            )
            .help(
                "write the proposition, `prove!(P) by ..`, or state the type of what it is part of",
            ),
        );
    }

    /// `names!(f, ..)` (`logic.strategy.names`), a `List<Name>`.
    pub(super) fn names_form(&mut self, n: Node<'r>) -> Ty {
        let names = exprs(n);
        if !self.names_allowed {
            self.report(
                Diagnostic::new(
                    codes::NAMES_PLACE,
                    "`names!` is written in the strategy after `by`",
                    n.span(),
                    "not in a closure that follows `by`",
                )
                .help("take the names as a parameter, `names: List<Name>`, and write `names!(..)` where the strategy is used"),
            );
        }
        if names.len() > MOST_NAMES {
            self.report(Diagnostic::new(
                codes::NAMES_PLACE,
                format!("`names!` takes at most {MOST_NAMES} names"),
                n.span(),
                format!("{} are written", names.len()),
            ));
        }
        for name in names {
            if let Some(f) = self.strategy_name(name) {
                self.names.insert(name.index(), f);
            }
        }
        let std = self.cx.reader.std();
        let (Some(list), Some(name)) = (std.lang_item("list"), std.lang_item("proof.name")) else {
            return self.unknown();
        };
        let none = self.tys.mk_list(&[]);
        let name = self.mk(Kind::Adt(name, none));
        let of = self.tys.mk_list(&[name]);
        self.mk(Kind::Adt(list, of))
    }

    /// The logic fn a name of `names!` is: a lemma, which may be named
    /// wherever it may be called, or a definition, which may be named only
    /// where `unfold!` may open it.
    fn strategy_name(&mut self, n: Node<'r>) -> Option<FnId> {
        let shown = n.text(self.text).trim().to_string();
        let refuse = |s: &mut Self, message: String, label: &str| {
            s.report(
                Diagnostic::new(
                    codes::UNFOLD_NOT_OPENABLE,
                    message,
                    n.span(),
                    label.to_string(),
                )
                .note("`names!` names lemmas, and logic fns whose bodies the strategy may open"),
            );
            None
        };
        let named = match n.kind() {
            K::PathExpr => self.named_fn(n),
            K::QualifiedExpr => match self.qualified_member(n) {
                None => Named::Reported,
                Some(m) => match m.implementation {
                    Some(_) => Named::Fn(m.declared, m.implementation),
                    None => Named::Member,
                },
            },
            _ => {
                return refuse(
                    self,
                    format!("`{shown}` is not a logic fn"),
                    "not a path to a logic fn",
                );
            }
        };
        let (fid, selected) = match named {
            Named::Fn(fid, selected) => (fid, selected),
            Named::Reported => return None,
            Named::Member => {
                return refuse(
                    self,
                    format!("nothing here says which implementation's `{shown}` this is"),
                    "a member of a trait",
                );
            }
            Named::Other => {
                return refuse(
                    self,
                    format!("`{shown}` is not a logic fn"),
                    "not a logic fn",
                );
            }
        };
        let f = &self.cx.sigs.fns[fid.0 as usize];
        if !f.logic {
            return refuse(
                self,
                format!("`{shown}` is not a logic fn"),
                "a run-time fn",
            );
        }
        if f.ret_mode == Mode::Val && self.kind(f.ret) == Kind::Proof {
            let permission = f.receiver.is_some_and(|(mode, _)| mode != Mode::Val)
                || f.params
                    .iter()
                    .any(|p| p.mode != Mode::Val || self.permission(p.ty))
                || f.needs.iter().any(|need| need.permission.is_some());
            if permission {
                return refuse(
                    self,
                    format!("the lemma `{shown}` takes a permission"),
                    "a strategy has no permission to give it",
                );
            }
            let Some(imp) = selected else {
                return Some(fid);
            };
            let supplied = self.cx.sigs.impls[imp.0 as usize].supplies(self.cx.sigs, &f.name);
            return match supplied {
                Some(own) => Some(own),
                None => refuse(
                    self,
                    format!("the implementation takes the trait's default for `{shown}`"),
                    "supplied by the trait",
                ),
            };
        }
        let has_body = f.trait_owner.is_some()
            || self
                .cx
                .reader
                .node(f.file, f.node)
                .child(K::Block)
                .is_some();
        if !has_body {
            return refuse(
                self,
                format!("`{shown}` has no logical body to open"),
                "a logic fn with no body has nothing to open",
            );
        }
        self.unfold_access(fid, selected, &[], n.span())
    }

    fn permission(&mut self, t: Ty) -> bool {
        let t = self.shallow(t);
        match self.kind(t) {
            Kind::Adt(id, _) => self.cx.reader.item(id).kind == ItemKind::Perm,
            _ => false,
        }
    }

    /// The function a path names, as a call of the path would, whether free
    /// or a type's own.
    fn named_fn(&mut self, path: Node<'r>) -> Named {
        let names = segments(path);
        let Some(&last) = names.last() else {
            return Named::Other;
        };
        let known = |f: Option<&FnId>| f.map_or(Named::Other, |&f| Named::Fn(f, None));
        match self.cx.reader.def(self.file, last.index()) {
            Some(Def::Local(l)) => return known(self.cx.sigs.local_fns.get(&(self.file, l.decl))),
            Some(Def::Item(id)) => return known(self.cx.sigs.fn_of_item.get(&id)),
            Some(Def::Member) => {}
            _ => return Named::Other,
        }
        let [.., qualifier, _] = names.as_slice() else {
            return Named::Other;
        };
        let base = self.cx.reader.def(self.file, qualifier.index());
        let name = last.text(self.text);
        let method = match base {
            Some(Def::Item(id)) if self.cx.sigs.adts.contains_key(&id) => {
                let receiver = self.qualifier_type(path, id);
                self.find_method(id, name, last, true, receiver)
            }
            Some(Def::SelfType) if let Some(receiver) = self.f.self_ty => {
                match self.kind(receiver) {
                    Kind::Adt(id, _) => self.find_method(id, name, last, true, Some(receiver)),
                    Kind::Param(_) => return Named::Member,
                    _ => {
                        let shown = self.show(receiver);
                        self.find_primitive_method(receiver, &shown, name, last, true)
                    }
                }
            }
            // a trait, or a parameter with a bound
            Some(Def::Item(_) | Def::Local(_)) => return Named::Member,
            _ => match std_name(base).and_then(|(name, _, _)| IntTy::from_name(name)) {
                Some(int) => {
                    let receiver = self.mk(Kind::Int(int));
                    self.find_primitive_method(receiver, int.name(), name, last, true)
                }
                None => return Named::Other,
            },
        };
        match method {
            Method::Fn(fid, selected) => Named::Fn(fid, selected),
            Method::Member(_) => Named::Member,
            Method::Unknown | Method::Size(_) => Named::Other,
            Method::Missing => Named::Reported,
        }
    }
}

enum Named {
    /// With the implementation, where it is the trait's declaration that is
    /// found.
    Fn(FnId, Option<ImplId>),
    /// a member of a trait, and which implementation's is not known
    Member,
    /// no function
    Other,
    /// the error is reported
    Reported,
}
