//! Where a type without values of its own may stand (`types.static`,
//! `perm.merged`). A `Merged` only says what an entry borrows, and an
//! associated type `Needs` or `NeedsMut` that is not known may be one.
use super::*;

impl Fcx<'_, '_> {
    /// The part of `ty` that is, or may be, an unsized type of permissions.
    fn unsized_part(&self, ty: Ty) -> Option<Ty> {
        match self.kind(ty) {
            Kind::Tuple(l) => {
                (0..self.tys.len(l)).find_map(|i| self.unsized_part(self.tys.at(l, i)))
            }
            Kind::Associated(id, member, ..) => {
                crate::record::record(crate::record::Dep::Item(id));
                let item = self.cx.reader.item(id);
                let name = self
                    .cx
                    .reader
                    .node(item.file, member)
                    .text(self.cx.reader.text(item.file));
                proverb_typed::lent_assoc(name).then_some(ty)
            }
            kind @ Kind::Adt(id, _) => {
                crate::record::record(crate::record::Dep::Item(id));
                self.cx.sigs.merged(kind).then_some(ty)
            }
            _ => None,
        }
    }

    /// Reports `ty` where only a type that has values may stand: `role` says
    /// where, as in "the type of a field".
    pub(super) fn sized(&mut self, ty: Ty, span: Span, role: &str) {
        let ty = self.final_type(ty);
        let Some(part) = self.unsized_part(ty) else {
            return;
        };
        let shown = self.show(part);
        let (what, why) = if matches!(self.kind(part), Kind::Associated(..)) {
            (
                format!("`{shown}` may be an unsized type"),
                format!("an implementation may choose an unsized type for `{shown}`"),
            )
        } else {
            (
                format!("`{shown}` is an unsized type"),
                "a `Merged` only says what is borrowed, and has no values".to_owned(),
            )
        };
        self.report(
            Diagnostic::new(
                codes::UNSIZED,
                format!("{what}, so it can't be {role}"),
                span,
                why,
            )
            .help("borrow it with `&mut` or `&`, in a parameter or a `needs` entry"),
        );
    }

    /// What a signature takes and gives by value.
    pub(super) fn signature_sized(&mut self) {
        let f = self.f.clone();
        for p in &f.params {
            if p.mode == Mode::Val {
                self.sized(p.ty, p.span, "taken by value");
            }
        }
        for e in &f.contract_tys {
            if e.mode == Mode::Val {
                let span = self.cx.reader.node(f.file, e.node).span();
                self.sized(e.ty, span, "taken by value");
            }
        }
        if let Some(span) = f.ret_span.filter(|_| f.ret_mode == Mode::Val) {
            self.sized(f.ret, span, "a result");
        }
    }

    /// The type arguments that a call gives or infers.
    pub(super) fn arguments_sized(&mut self, span: Span, callee: &FnSig, arguments: &[Ty]) {
        for (g, &t) in callee.generics.iter().zip(arguments) {
            // `Self` is no parameter that anyone writes
            if g.kind == GenericKind::Type && Some(t) != callee.self_ty && g.decl != u32::MAX {
                self.sized(
                    t,
                    span,
                    &format!("given for the type parameter `{}`", g.name),
                );
            }
        }
    }

    /// The variables that a body declares.
    pub(super) fn locals_sized(&mut self) {
        let mut found: Vec<(Span, Ty)> = (self.locals.values())
            .filter(|l| matches!(l.origin, Origin::Let))
            .map(|l| (l.span, l.ty))
            .collect();
        found.sort_by_key(|(span, _)| span.start);
        for (span, ty) in found {
            self.sized(ty, span, "the type of a variable");
        }
    }
}
