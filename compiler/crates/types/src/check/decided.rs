//! The parts of a decided proposition whose decider depends on types
//! (`logic.decide.forms`): `a === b` at a type other than a number or
//! `bool`, which an implementation of `std::logical::DecidableEq` decides,
//! and a call of a fn with `#[decidable(p)]`, which `p`'s decider decides
//! where the bounds of `p` hold.
//!
//! The types may be known only at the end of the body, so a site is noted
//! before it is checked and its implementations are found in
//! [`Fcx::finish`]. One without them stays an ordinary equation or call,
//! which elaboration reports as a proposition with no decider.

use super::*;
use crate::items::Decidable;

/// An equation in `decide!` with the implementation that decides it.
pub(super) struct Decided {
    /// The comparison, or the operator's token in a chain.
    pub node: u32,
    /// `DecidableEq::same`, and the type it compares.
    pub member: FnId,
    pub ty: Ty,
    pub by: CallImpl,
}

/// The sites of the equations and of the calls that deciding `p` decides:
/// those `p` is made of, and not one inside an operand or an argument.
fn sites(p: Node<'_>, text: &str, out: &mut Vec<u32>) {
    match p.kind() {
        K::ParenExpr | K::NamedCond | K::PrefixExpr => {
            for e in exprs(p) {
                sites(e, text, out);
            }
        }
        K::BinExpr => {
            // an operator may be several tokens, `&` and `&`
            let tokens = p.children().filter(|c| c.is_token());
            let Some(op) = tokens
                .map(|c| c.span())
                .reduce(|a, b| Span::new(a.start, b.end))
            else {
                return;
            };
            match &text[op.start as usize..op.end as usize] {
                "&&" | "||" | "==>" | "<==>" => {
                    for e in exprs(p) {
                        sites(e, text, out);
                    }
                }
                "===" | "!==" => out.push(p.index()),
                _ => {}
            }
        }
        K::ChainExpr => {
            let (_, links) = chain::parts(p, text);
            out.extend(links.iter().filter(|l| l.op == "===").map(|l| l.key));
        }
        // the condition is a `bool`, and decides nothing here
        K::IfExpr => {
            for branch in exprs(p).into_iter().skip(1) {
                sites(branch, text, out);
            }
        }
        K::MatchExpr => {
            for arm in p.children().filter(|c| c.kind() == K::MatchArm) {
                if let Some(body) = exprs(arm).last() {
                    sites(*body, text, out);
                }
            }
        }
        K::Block => {
            if let Some(value) = block_tail(p) {
                sites(value, text, out);
            }
        }
        K::QuantExpr | K::MatchesExpr => {
            if let Some(last) = exprs(p).last() {
                sites(*last, text, out);
            }
        }
        K::CallExpr | K::MethodCall => out.push(p.index()),
        _ => {}
    }
}

/// The site under which the call at `call` has the decider of its result:
/// its arguments, which name no function of their own.
pub(crate) fn decider_site(call: Node<'_>) -> Option<u32> {
    Some(call.child(K::Args)?.index())
}

impl<'r> Fcx<'_, 'r> {
    /// Notes what `decide!(p)` decides, before `p` is checked.
    pub(super) fn deciding(&mut self, p: Node<'r>) {
        sites(p, self.text, &mut self.deciding);
    }

    /// `#[decidable]` and `#[decidable(p)]` (`logic.decide.fn`), on a logic
    /// fn that returns `Prop`. Its body is decided as `decide!` of it is.
    pub(super) fn decidable(&mut self, decl: Node<'r>) {
        if self.f.logic
            && matches!(self.kind(self.f.ret), Kind::Prop)
            && let Some(body) = decl.child(K::Block)
        {
            self.deciding(body);
        }
        let Some(attribute) = proverb_syntax::decidable(decl) else {
            return;
        };
        let member = self.f.trait_owner.is_some()
            || (self.f.owner).is_some_and(|i| self.cx.sigs.impls[i.0 as usize].interface.is_some());
        let refused = if !self.f.logic || !matches!(self.kind(self.f.ret), Kind::Prop) {
            Some((
                "the function does not return `Prop`",
                "only a `logic fn` that returns `Prop` states a proposition to decide",
            ))
        } else if member {
            Some((
                "the function is a member of a trait",
                "the trait fixes the signature of its members, and `#[decidable]` is part of a signature",
            ))
        } else {
            None
        };
        if let Some((label, note)) = refused {
            let message = "`#[decidable]` does not apply to this function";
            let d = Diagnostic::new(codes::MISMATCH, message, attribute.span(), label);
            self.report(d.note(note).help("remove the attribute"));
            return;
        }
        let Some(p) = proverb_syntax::decidable_proof(attribute) else {
            return;
        };
        let Some(Decidable::By(named)) = self.f.decidable else {
            return;
        };
        let sigs = self.cx.sigs;
        let module = |f: FileId| self.cx.reader.std().file(f).module;
        let proof = named
            .and_then(|id| sigs.fn_of_item.get(&id))
            .map(|f| &sigs.fns[f.0 as usize])
            .filter(|sig| sig.logic && module(sig.file) == module(self.file));
        let name = p.text(self.text);
        let label = match proof {
            None => format!("`{name}` is not a logic function of this module"),
            Some(sig)
                if (sig.generics.len(), sig.params.len(), sig.needs.len())
                    != (
                        self.f.generics.len(),
                        self.f.params.len(),
                        self.f.needs.len(),
                    ) =>
            {
                format!("`{name}` does not have the parameters of `{}`", self.f.name)
            }
            Some(_) => return,
        };
        let message = format!(
            "`{name}` does not prove what a decider of `{}` needs",
            self.f.name
        );
        let d = Diagnostic::new(codes::MISMATCH, message, p.span(), label)
            .note("`#[decidable(p)]` names a logic function with the parameters and `needs` of this one, whose result is `@(d(xs) === true <==> f(xs))` for a logic function `d`");
        self.report(d);
    }

    /// The calls noted of a fn with `#[decidable(p)]`, each with `p` and its
    /// type arguments, which are the call's.
    pub(super) fn decided_calls(
        &self,
        calls: &[(u32, FnId, Vec<Ty>)],
    ) -> Vec<(u32, FnId, Vec<Ty>)> {
        let sigs = self.cx.sigs;
        let mut out = Vec::new();
        for (node, f, arguments) in calls {
            if self.deciding.contains(node)
                && let Some(Decidable::By(Some(p))) = sigs.fns[f.0 as usize].decidable
                && let Some(p) = sigs.fn_of_item.get(&p)
                && let Some(site) = decider_site(self.cx.reader.node(self.file, *node))
            {
                out.push((site, *p, arguments.clone()));
            }
        }
        out
    }

    /// The implementation that decides each equation noted, where its type
    /// has one.
    pub(super) fn decided(&mut self) -> Vec<Decided> {
        let sigs = self.cx.sigs;
        let found = std::mem::take(&mut self.decided);
        let member = self
            .cx
            .reader
            .std()
            .lang_item("logic.decidable_eq")
            .and_then(|interface| {
                let methods = &sigs.traits.get(&interface)?.methods;
                let same = methods
                    .iter()
                    .find(|m| sigs.fns[m.0 as usize].name == "same")?;
                Some((interface, *same))
            });
        let Some((interface, member)) = member else {
            return Vec::new();
        };
        let mut out = Vec::new();
        if let Some(&(node, _)) = found.first() {
            self.refused_field(node, |this, own, ty| {
                (ty != own && this.contains_ty(ty, own))
                    .then(|| format!("which has `{}` itself inside", this.show(own)))
            });
        }
        for (node, ty) in found {
            let ty = self.final_type(ty);
            if self.number(ty).is_some()
                || matches!(self.kind(ty), Kind::Bool | Kind::Unknown | Kind::Error)
            {
                continue;
            }
            // a runtime operand is its model (`types.logical.model.structural`)
            let ty = self.compared_model(ty);
            let ty = self.final_type(ty);
            let goal = TraitApplication {
                interface,
                receiver: ty,
                arguments: Vec::new(),
            };
            match crate::founded::relation_evidence(sigs, &mut self.tys, &self.f, &goal) {
                Ok(by) => out.push(Decided {
                    node,
                    member,
                    ty,
                    by,
                }),
                Err(crate::founded::RelationFailure::Unpublished) => continue,
                Err(crate::founded::RelationFailure::Missing) => {
                    self.refused_field(node, |this, _, field| {
                        (this.compared_model(field) == ty)
                            .then(|| "which has no `DecidableEq`".to_string())
                    })
                }
            }
        }
        out
    }

    /// The type whose derived implementation has the equation `node` in its
    /// body (`gen.derive.decidable-eq`).
    fn derived_for(&self, node: u32) -> Option<(Ty, &'r crate::items::AdtSig)> {
        let expansion = self.cx.reader.std().file(self.file).expansion.as_ref()?;
        if self.cx.reader.node(self.file, node).span().start < expansion.written {
            return None;
        }
        let own = self.f.self_ty?;
        // the implementation for a type's model
        let own = match self.kind(own) {
            Kind::Associated(_, _, args, _) => *self.tys.list(args).first()?,
            _ => own,
        };
        match self.kind(own) {
            Kind::Adt(id, _) => Some((own, self.cx.sigs.adts.get(&id)?)),
            _ => None,
        }
    }

    /// Reports the first field that `refused` takes, of the type that the
    /// derive which wrote the equation `node` is for. An equation elsewhere
    /// is elaboration's to report.
    fn refused_field(&mut self, node: u32, refused: impl Fn(&mut Self, Ty, Ty) -> Option<String>) {
        let Some((own, adt)) = self.derived_for(node) else {
            return;
        };
        let fields = (adt.fields.iter())
            .filter(|f| !f.proof)
            .map(|f| (&f.name, f.span, f.ty, "is"));
        let payloads = (adt.variants.iter())
            .flat_map(|v| v.payload.iter().map(|t| (&v.name, v.span, *t, "holds")));
        for (name, span, ty, has) in fields.chain(payloads) {
            let Some(why) = refused(self, own, ty) else {
                continue;
            };
            let message = format!("`{name}` {has} a `{}`, {why}", self.show(ty));
            let at = self.cx.reader.node(self.file, node).span();
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                message,
                at,
                "this derive compares every field",
            );
            self.report(d.also(span, "declared here").help(format!(
                "implement `DecidableEq` for `{}` by hand, or change this part of it",
                adt.name
            )));
            return;
        }
    }
}
