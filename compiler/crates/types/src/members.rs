//! An implementation's members against their trait's declarations
//! (`gen.trait.contract`): each has the signature its trait declares, with
//! `Self` and the trait's parameters in place and its own parameters
//! renamed in order. Propositions are compared by the core.

use crate::codes;
use crate::items::{FnSig, GenericKind, ImplId, ImplSig, Reader, Sigs, TraitSig};
use crate::ty::{Kind, Store, Ty, Types};
use proverb_resolve::{Def, FileId};
use proverb_syntax::{Diagnostic, Kind as K, Source, Span};

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for (i, imp) in sigs.impls.iter().enumerate() {
        if sigs.done(imp.file) {
            continue;
        }
        let Some((Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(interface) else {
            continue;
        };
        let trait_name = &reader.resolved().world.item(*interface).name;
        if let Some(d) = required(reader, sigs, imp, tr, trait_name) {
            out.push((imp.file, d));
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
                imp: ImplId(i as u32),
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
                out.push((own.file, d));
            }
        }
    }
    out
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
            None => a.value.is_some(),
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
        if m.restated_by.is_none()
            && !imp
                .methods
                .iter()
                .any(|id| sigs.fns[id.0 as usize].name == m.name)
            && reader.node(m.file, m.node).child(K::Block).is_none()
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
            d.related(&Source::new(&f.path, &f.text), there, label)
        };
    }
    Some(d.help(format!(
        "provide a definition for {names} in this implementation"
    )))
}

struct Member<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    store: Types<'a>,
    imp: ImplId,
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
        if let (Some(a), Some(b)) = (own.written_receiver, declared.written_receiver)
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
    }

    /// The declared type with the implementation's in place, and both with
    /// the projections of exactly known implementations taken.
    fn normal(&mut self, t: Ty, args: &[Ty]) -> Ty {
        let t = self.store.subst(t, args);
        crate::projection::direct(self.sigs, &mut self.store, Some(self.imp), t)
    }

    fn same(&mut self, own: Ty, declared: Ty, args: &[Ty]) -> bool {
        let a = crate::projection::direct(self.sigs, &mut self.store, Some(self.imp), own);
        let b = self.normal(declared, args);
        // what was not understood is reported where it is written
        a == b || unclear(&self.store, a) || unclear(&self.store, b)
    }

    fn show_own(&mut self, t: Ty) -> String {
        let t = crate::projection::direct(self.sigs, &mut self.store, Some(self.imp), t);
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
            d.related(&Source::new(&f.path, &f.text), there, label)
        };
        self.found = Some(d);
    }
}

/// Whether a type holds something this stage did not understand.
fn unclear(store: &impl Store, t: Ty) -> bool {
    match store.kind(t) {
        Kind::Unknown | Kind::Error | Kind::Var(_) => true,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l) => {
            (0..store.len(l)).any(|i| unclear(store, store.at(l, i)))
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => unclear(store, e),
        Kind::Arrow(a, b) => unclear(store, a) || unclear(store, b),
        Kind::FnPtr(l, r, _) => {
            (0..store.len(l)).any(|i| unclear(store, store.at(l, i))) || unclear(store, r)
        }
        _ => false,
    }
}
