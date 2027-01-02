//! An implementation's members against their trait's declarations
//! (`gen.trait.contract`): each has the signature its trait declares, with
//! `Self` and the trait's parameters in place and its own parameters
//! renamed in order. Core checks conversion after the source structure check.

use crate::codes;
use crate::items::{FnSig, GenericKind, ImplId, ImplSig, Reader, Sigs, TraitSig};
use crate::revise::Row;
use crate::ty::{Kind, Store, Ty, Types};
use proverb_resolve::{Def, FileId};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for i in sigs.pending_impls() {
        let _row = sigs.report_reads.note(Row::Impl(i));
        let imp = &sigs.impls[i];
        let Some((Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(interface) else {
            continue;
        };
        let trait_name = &reader.item(*interface).name;
        if let Some(d) = required(reader, sigs, imp, tr, trait_name) {
            out.push(sigs.impl_diagnostic(reader, i, (imp.file, d)));
        }
        let Some(arguments) = &imp.interface_args else {
            continue;
        };
        if tr.generics.iter().any(|g| g.kind != GenericKind::Type)
            || arguments.len() != tr.generics.len()
        {
            continue;
        }
        for &f in &imp.methods {
            let own = &sigs.fns[f.0 as usize];
            let Some(declared) = tr
                .methods
                .iter()
                .map(|m| &sigs.fns[m.0 as usize])
                .find(|m| m.name == own.name)
            else {
                continue;
            };
            let mut cx = Member {
                reader,
                sigs,
                store: Types::new(&sigs.interner),
                imp: Some(ImplId(i as u32)),
                own,
                declared,
                trait_name,
                found: None,
            };
            cx.compare(
                imp.self_ty,
                arguments,
                imp.generics.len(),
                1 + tr.generics.len(),
            );
            if let Some(d) = cx.found {
                out.push(sigs.impl_diagnostic(reader, i, (own.file, d)));
            }
        }
    }
    out
}

pub(crate) fn required_method(reader: &Reader<'_>, method: &FnSig) -> bool {
    method.restated_by.is_none()
        && reader
            .node(method.file, method.node)
            .child(K::Block)
            .is_none()
}

/// Before a subject exists a declaring template has no concrete impl row.
/// Both methods bind Self at index zero. Compare under that binder, leaving
/// the usual instantiated checks and Core conversion in place at each use.
pub(crate) fn template_matches(
    reader: &Reader<'_>,
    sigs: &Sigs,
    trait_name: &str,
    own: &FnSig,
    declared: &FnSig,
) -> bool {
    let mut cx = Member {
        reader,
        sigs,
        store: Types::new(&sigs.interner),
        imp: None,
        own,
        declared,
        trait_name,
        found: None,
    };
    let receiver = cx.store.mk(Kind::Param(0));
    cx.compare(receiver, &[], 1, 1);
    cx.found.is_none()
}

/// Presence depends only on the declarations, even for an unused
/// implementation or a head whose arguments we cannot yet substitute.
/// Report the missing members together at the implementation header.
fn required(
    reader: &Reader<'_>,
    sigs: &Sigs,
    imp: &ImplSig,
    tr: &TraitSig,
    trait_name: &str,
) -> Option<Diagnostic> {
    let mut missing = Vec::new();
    for a in &tr.associated {
        let provided = match imp.associated.iter().find(|own| own.name == a.name) {
            Some(own) => own.value.is_some(),
            // by the trait's default, or worked out (`values.drop.derive`)
            None => a.value.is_some() || imp.associated_value(&a.name).is_some(),
        };
        if !provided {
            missing.push((
                "associated type",
                &a.name,
                tr.file,
                reader.node(tr.file, a.node).span(),
            ));
        }
    }
    for &id in &tr.methods {
        let m = &sigs.fns[id.0 as usize];
        if required_method(reader, m)
            && !imp
                .methods
                .iter()
                .any(|id| sigs.fns[id.0 as usize].name == m.name)
        {
            missing.push(("function", &m.name, m.file, m.name_span));
        }
    }
    // In an example `..` explicitly stands for unlisted declarations.
    // The independent Core check still requires a complete implementation.
    if missing.is_empty()
        || reader
            .node(imp.file, imp.node)
            .child(K::ItemList)?
            .child(K::Elided)
            .is_some()
    {
        return None;
    }
    let names = missing
        .iter()
        .map(|(_, name, _, _)| format!("`{name}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let what = if missing.len() == 1 {
        missing[0].0
    } else {
        "members"
    };
    let mut d = Diagnostic::new(
        codes::GENERIC_REQUIREMENT,
        format!("this implementation of `{trait_name}` is missing {names}"),
        crate::founded::header(reader, imp.file, imp.node),
        format!("define the missing {what} here"),
    );
    for (kind, name, file, there) in missing {
        let label = format!("`{trait_name}` requires the {kind} `{name}`");
        d = if file == imp.file {
            d.also(there, label)
        } else {
            let f = reader.resolved().world.file(file);
            d.related(&f.source(), there, label)
        };
    }
    Some(d.help(format!(
        "provide a definition for {names} in this implementation"
    )))
}

/// `open` where proof search could see no body (`logic.fn.open`): on a
/// declaration without a body that is not a trait's member, and on a
/// recursive fn by its measure. A recursive call
/// in the body is found when the body is checked.
pub(crate) fn open_marks(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for f in sigs.pending_functions().filter(|f| f.open) {
        let decl = reader.node(f.file, f.node);
        let Some(mark) = decl.child(proverb_syntax::Kind::OpenMark) else {
            continue;
        };
        let trait_member = f.owner.is_none() && f.trait_owner.is_some();
        let (why, help) = if decl.child(proverb_syntax::Kind::Block).is_none() && !trait_member {
            ("it has no body to see", "give it a body, or remove `open`")
        } else if decl
            .children()
            .find_map(proverb_syntax::decreases_measure)
            .is_some()
        {
            (
                "a fn with `#[decreases]` is recursive, and a recursive body is never seen by proof search",
                RECURSIVE_HELP,
            )
        } else {
            continue;
        };
        out.push((f.file, open_misplaced(&f.name, mark.span(), why, help)));
    }
    out
}

/// How a recursive fn is opened instead of by `open`.
pub(crate) const RECURSIVE_HELP: &str =
    "remove `open`; a proof can still open one application with `unfold!`";

/// P0283 at the `open` word.
pub(crate) fn open_misplaced(name: &str, at: Span, why: &str, help: &str) -> Diagnostic {
    Diagnostic::new(
        codes::OPEN_MISPLACED,
        format!("`{name}` cannot be `open`"),
        at,
        "written here",
    )
    .note(why.to_string())
    .help(help.to_string())
}

struct Member<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    store: Types<'a>,
    imp: Option<ImplId>,
    own: &'a FnSig,
    declared: &'a FnSig,
    trait_name: &'a str,
    /// the first difference
    found: Option<Diagnostic>,
}

impl Member<'_, '_> {
    fn compare(&mut self, receiver: Ty, arguments: &[Ty], impl_count: usize, trait_count: usize) {
        let (own, declared) = (self.own, self.declared);
        let own_generics = &own.generics[impl_count.min(own.generics.len())..];
        let declared_generics = &declared.generics[trait_count.min(declared.generics.len())..];
        if own.logic != declared.logic {
            let (here, there) = if declared.logic {
                ("an ordinary", "a logic")
            } else {
                ("a logic", "an ordinary")
            };
            let message = format!(
                "`{}` is {there} function in `{}`, and {here} one here",
                own.name, self.trait_name
            );
            self.report(codes::MISMATCH, message, own.name_span, "declared here");
            if let Some(d) = self.found.take() {
                self.found =
                    Some(d.help("an implementation must preserve whether this method is logical"));
            }
            return;
        }
        // `open` is part of the signature, and the trait decides it
        // (`logic.fn.open`)
        if own.open != declared.open {
            let message = if declared.open {
                format!(
                    "`{}` is `open` in `{}`, and not here",
                    own.name, self.trait_name
                )
            } else {
                format!(
                    "`{}` is `open` here, and not in `{}`",
                    own.name, self.trait_name
                )
            };
            self.report(codes::OPEN_DIFFERS, message, own.name_span, "declared here");
            if let Some(d) = self.found.take() {
                let help = if declared.open {
                    "write `open logic fn`: the trait decides whether its member's body is seen by proof search"
                } else {
                    "remove `open`: the trait decides whether its member's body is seen by proof search"
                };
                self.found = Some(d.help(help));
            }
            return;
        }
        let kinds = |gs: &[crate::items::Generic]| gs.iter().map(|g| g.kind).collect::<Vec<_>>();
        if kinds(own_generics) != kinds(declared_generics) {
            let (n, m) = (own_generics.len(), declared_generics.len());
            let message = if n == m {
                format!(
                    "`{}` has parameters of other kinds than its declaration in `{}`",
                    own.name, self.trait_name
                )
            } else {
                format!(
                    "`{}` has {n} generic parameter{} here, and its declaration in `{}` has {m}",
                    own.name,
                    if n == 1 { "" } else { "s" },
                    self.trait_name
                )
            };
            return self.report(codes::WRONG_COUNT, message, own.name_span, "declared here");
        }
        // the trait's scope: `Self`, the trait's parameters, then the
        // member's own, which are the implementation member's in order
        let mut args = vec![receiver];
        args.extend_from_slice(arguments);
        for j in 0..own_generics.len() {
            args.push(self.store.mk(Kind::Param((impl_count + j) as u32)));
        }
        match (own.receiver, declared.receiver) {
            (Some((a, _)), Some((b, _))) if a != b => {
                let message = format!(
                    "`{}` takes `self` {} here, and {} in `{}`",
                    own.name,
                    a.written(),
                    b.written(),
                    self.trait_name
                );
                return self.report(codes::WRONG_MODE, message, own.name_span, "declared here");
            }
            (Some(_), None) | (None, Some(_)) => {
                let message = format!(
                    "`{}` {} `self` here, and {} in `{}`",
                    own.name,
                    if own.receiver.is_some() {
                        "takes"
                    } else {
                        "does not take"
                    },
                    if declared.receiver.is_some() {
                        "takes it"
                    } else {
                        "does not"
                    },
                    self.trait_name
                );
                return self.report(codes::WRONG_COUNT, message, own.name_span, "declared here");
            }
            _ => {}
        }
        // Where bare self is allowed, Self is its own model. When only one
        // side spells a type, compare in the same scopes as the parameters.
        let mut actual = own.written_receiver;
        let mut expected = declared.written_receiver;
        if own.logic && actual.is_some() != expected.is_some() {
            if actual.is_none() {
                actual = crate::projection::model_projection(self.sigs, &mut self.store, receiver);
            } else {
                let this = self.store.mk(Kind::Param(0));
                expected = crate::projection::model_projection(self.sigs, &mut self.store, this);
            }
        }
        if let (Some(a), Some(b)) = (actual, expected)
            && !self.same(a, b, &args)
        {
            let message = format!(
                "the receiver of `{}` differs from its declaration in `{}`",
                own.name, self.trait_name
            );
            return self.report(codes::MISMATCH, message, own.name_span, "declared here");
        }
        if own.params.len() != declared.params.len() {
            let (n, m) = (own.params.len(), declared.params.len());
            let message = format!(
                "`{}` takes {n} argument{} here, and its declaration in `{}` takes {m}",
                own.name,
                if n == 1 { "" } else { "s" },
                self.trait_name
            );
            return self.report(codes::WRONG_COUNT, message, own.name_span, "declared here");
        }
        for (a, b) in own.params.iter().zip(&declared.params) {
            if a.mode != b.mode {
                let message = format!(
                    "`{}` takes `{}` {} here, and {} in `{}`",
                    own.name,
                    a.name,
                    a.mode.written(),
                    b.mode.written(),
                    self.trait_name
                );
                return self.report(codes::WRONG_MODE, message, a.span, "declared here");
            }
            if !self.same(a.ty, b.ty, &args) {
                let expected = self.show_declared(b.ty, &args);
                let message = format!(
                    "`{}` takes `{}` as `{}` here, and as `{expected}` in `{}`",
                    own.name,
                    a.name,
                    self.show_own(a.ty),
                    self.trait_name
                );
                return self.report(codes::MISMATCH, message, a.span, "declared here");
            }
        }
        let at = own.ret_span.unwrap_or(own.name_span);
        if own.ret_mode != declared.ret_mode {
            let message = format!(
                "`{}` returns {} here, and {} in `{}`",
                own.name,
                own.ret_mode.written(),
                declared.ret_mode.written(),
                self.trait_name
            );
            return self.report(codes::WRONG_MODE, message, at, "declared here");
        }
        if own.ret_places != declared.ret_places {
            let message = format!(
                "`{}` returns its places in other modes than in `{}`",
                own.name, self.trait_name
            );
            return self.report(codes::WRONG_MODE, message, at, "declared here");
        }
        if !self.same(own.ret, declared.ret, &args) {
            let expected = self.show_declared(declared.ret, &args);
            let message = format!(
                "`{}` returns `{}` here, and `{expected}` in `{}`",
                own.name,
                self.show_own(own.ret),
                self.trait_name
            );
            self.report(codes::MISMATCH, message, at, "declared here");
        }
        if self.found.is_none()
            && let Some((span, what)) = self.contract_difference()
        {
            self.report(
                codes::MISMATCH,
                format!("{what} does not match the trait declaration"),
                span,
                "declared here",
            );
        }
    }

    /// Conversion can compute arithmetic. Reject disagreements in the
    /// fixed structure of a proposition before that information is lost.
    /// Calls, projections and openings still need the instantiated witness
    /// (gen.trait.contract.restate). A deferred subtree does not excuse a
    /// difference in a sibling.
    fn proposition_difference(&self, a: Node<'_>, b: Node<'_>) -> bool {
        fn inner(mut n: Node<'_>) -> Node<'_> {
            while matches!(n.kind(), K::ProofType | K::ParenExpr)
                && let Some(e) = n.children().find(|c| !c.is_token())
            {
                n = e;
            }
            n
        }
        let (a, b) = (inner(a), inner(b));
        let param = |f: &FnSig, n: Node<'_>| {
            let id = crate::items::last_segment(n)?;
            let Def::Local(l) = self.reader.def(f.file, id.index())? else {
                return None;
            };
            f.params.iter().position(|p| p.decl == l.decl)
        };
        let fixed = |f: &FnSig, n: Node<'_>| match n.kind() {
            K::PathExpr => param(f, n).is_some(),
            K::BinExpr | K::PrefixExpr | K::ChainExpr | K::Lit => true,
            _ => false,
        };
        if a.kind() != b.kind() {
            return fixed(self.own, a) && fixed(self.declared, b);
        }
        match a.kind() {
            K::PathExpr => matches!((param(self.own, a), param(self.declared, b)),
                (Some(i), Some(j)) if i != j),
            K::Lit => {
                let value = |f: &FnSig, n: Node<'_>| {
                    let tok = n.children().next()?;
                    match tok.kind() {
                        K::Int => Some((
                            K::Int,
                            crate::check::int_value(tok.text(self.reader.text(f.file)))?.0,
                        )),
                        K::True | K::False => Some((tok.kind(), 0)),
                        _ => None,
                    }
                };
                matches!((value(self.own, a), value(self.declared, b)),
                    (Some(x), Some(y)) if x != y)
            }
            K::BinExpr | K::PrefixExpr | K::ChainExpr => {
                a.children().count() != b.children().count()
                    || a.children().zip(b.children()).any(|(x, y)| {
                        if x.is_token() || y.is_token() {
                            x.kind() != y.kind()
                        } else {
                            self.proposition_difference(x, y)
                        }
                    })
            }
            _ => false,
        }
    }

    fn contract_difference(&self) -> Option<(Span, &'static str)> {
        let (a, b) = (self.own, self.declared);
        let (x, y) = (
            self.reader.node(a.file, a.node),
            self.reader.node(b.file, b.node),
        );
        for (p, q) in a.params.iter().zip(&b.params) {
            if let (Some(i), Some(j)) = (p.proof_type, q.proof_type)
                && self.proposition_difference(
                    self.reader.node(a.file, i),
                    self.reader.node(b.file, j),
                )
            {
                return Some((p.span, "the proof parameter"));
            }
        }
        if let (Some(p), Some(q)) = (
            x.child(K::Ret).and_then(|r| r.proof_annotation()),
            y.child(K::Ret).and_then(|r| r.proof_annotation()),
        ) && self.proposition_difference(p, q)
        {
            return Some((p.span(), "the logical method's signature"));
        }
        for (k, what) in [(K::Needs, "the requirement"), (K::Gives, "the guarantee")] {
            for (p, q) in
                crate::items::contract_entries(x, k).zip(crate::items::contract_entries(y, k))
            {
                if let (Some(m), Some(n)) = (p.proof_annotation(), q.proof_annotation())
                    && self.proposition_difference(m, n)
                {
                    return Some((m.span(), what));
                }
            }
        }
        None
    }

    /// The declared type with the implementation's in place, and both with
    /// the projections of exactly known implementations taken.
    fn normal(&mut self, t: Ty, args: &[Ty]) -> Ty {
        let t = self.store.subst(t, args);
        crate::projection::direct(self.sigs, &mut self.store, self.imp, t)
    }

    fn same(&mut self, own: Ty, declared: Ty, args: &[Ty]) -> bool {
        let a = crate::projection::direct(self.sigs, &mut self.store, self.imp, own);
        let b = self.normal(declared, args);
        // what was not understood is reported where it is written
        a == b || unclear(&self.store, a) || unclear(&self.store, b)
    }

    fn show_own(&mut self, t: Ty) -> String {
        let t = crate::projection::direct(self.sigs, &mut self.store, self.imp, t);
        crate::show_in(self.reader, &self.store, &self.own.generics, t)
    }

    fn show_declared(&mut self, t: Ty, args: &[Ty]) -> String {
        let t = self.normal(t, args);
        crate::show_in(self.reader, &self.store, &self.own.generics, t)
    }

    fn report(&mut self, code: proverb_syntax::Code, message: String, at: Span, label: &str) {
        let d = Diagnostic::new(code, message, at, "differs from the trait's declaration")
            .note("a member of an implementation has the signature its trait declares, with `Self` and the trait's parameters in place");
        let there = self.declared.name_span;
        let d = if self.declared.file == self.own.file {
            d.also(there, label)
        } else {
            let f = self.reader.resolved().world.file(self.declared.file);
            d.related(&f.source(), there, label)
        };
        self.found = Some(d);
    }
}

/// Whether a type holds something this stage did not understand.
fn unclear(store: &impl Store, t: Ty) -> bool {
    match store.kind(t) {
        Kind::Unknown | Kind::Error | Kind::Var(_) => true,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => {
            (0..store.len(l)).any(|i| unclear(store, store.at(l, i)))
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            unclear(store, e)
        }
        Kind::Arrow(a, b) => unclear(store, a) || unclear(store, b),
        Kind::FnPtr(l, r, _) => {
            (0..store.len(l)).any(|i| unclear(store, store.at(l, i))) || unclear(store, r)
        }
        _ => false,
    }
}
