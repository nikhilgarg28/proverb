//! RFC 0050 U2: the parameters and local names that nothing uses. A use is
//! any reference resolution recorded inside the declaration: in its
//! signature, its contract or its body.

use super::{Fcx, Origin};
use crate::codes;
use crate::items::AdtKind;
use crate::ty::Kind;
use proverb_resolve::Def;
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

impl<'c, 'r> Fcx<'c, 'r> {
    pub(super) fn unused_locals(&mut self, decl: Node<'r>) {
        let resolved = self.cx.reader.unrecorded();
        crate::record::record(crate::record::Dep::Std);
        if resolved.world.beside_std(self.f.file) {
            return;
        }
        // a trait fixes the parameters of its members, declared there or
        // in an implementation of it
        let fixed = self.f.trait_owner.is_some()
            || self
                .f
                .owner
                .is_some_and(|i| self.cx.sigs.impls[i.0 as usize].interface.is_some());
        let uses = &resolved.files[self.f.file.0 as usize].uses;
        let (from, to) = (decl.index(), decl.end_index());
        let first = uses.partition_point(|u| u.at < from);
        let mut used: Vec<u32> = uses[first..]
            .iter()
            .take_while(|u| u.at < to)
            .filter_map(|u| match u.def {
                Def::Local(l) => Some(l.decl),
                _ => None,
            })
            .collect();
        used.sort_unstable();
        let mut found: Vec<_> = self
            .locals
            .iter()
            .filter(|(_, l)| match l.origin {
                Origin::Receiver | Origin::Result | Origin::Register => false,
                Origin::Param | Origin::Need | Origin::ContractPermission => !fixed,
                Origin::Let | Origin::Alias | Origin::Match | Origin::Logic => true,
            })
            .map(|(decl, l)| {
                let used = used.binary_search(decl).is_ok();
                (*decl, l.span, l.name.clone(), l.origin, l.ty, used)
            })
            .collect();
        found.sort_by_key(|(_, span, ..)| span.start);
        // a name that a branch left out by configuration has may be used in
        // another build (`cfg.helpers`)
        let elsewhere = std::cell::OnceCell::new();
        let elsewhere = |name: &str| {
            let words = || {
                decl.left_out_words(self.cx.reader.text(self.f.file))
                    .collect()
            };
            let words: &std::collections::HashSet<&str> = elsewhere.get_or_init(words);
            words.contains(name)
        };
        found.retain(|(.., name, _, _, used)| *used || !elsewhere(name));
        for (decl, span, name, origin, ty, used) in found {
            // a `needs` entry or a proof may be used by a proof that
            // search finds: elaboration says whether one is
            if !used
                && !name.starts_with('_')
                && (matches!(origin, Origin::Need | Origin::ContractPermission) || self.proof(ty))
            {
                self.unwritten.push(decl);
                continue;
            }
            if matches!(origin, Origin::Need | Origin::ContractPermission) {
                continue;
            }
            // a pattern name that is also the matched enum's variant (G5),
            // used or not
            if origin != Origin::Param
                && let Some(path) = self.variant_named(&name, ty)
            {
                self.binding_named_as_variant(span, &name, path);
                continue;
            }
            // a linear value nothing uses is an error already: it is never
            // consumed
            if used || name.starts_with('_') || self.may_be_linear(ty) {
                continue;
            }
            let d = if origin == Origin::Param {
                Diagnostic::new(
                    codes::UNUSED_PARAMETER,
                    format!("the parameter `{name}` is never used"),
                    span,
                    "unused parameter",
                )
                .fix(
                    "begin its name with `_` if callers must still pass it, or remove it",
                    span,
                    format!("_{name}"),
                )
            } else {
                let binder = self.cx.reader.node(self.f.file, decl);
                // A shorthand field's token names both the field and the binding.
                let replacement = if binder.parent().is_some_and(|p| p.kind() == K::FieldPat) {
                    format!("{name}: _{name}")
                } else {
                    format!("_{name}")
                };
                Diagnostic::new(
                    codes::UNUSED_LOCAL,
                    format!("`{name}` is never used"),
                    span,
                    "unused name",
                )
                .fix("begin the name with `_`, or remove it", span, replacement)
            };
            self.report(d);
        }
    }

    /// Whether a value of `ty` is a proof.
    fn proof(&mut self, ty: crate::Ty) -> bool {
        let ty = self.final_type(ty);
        matches!(self.kind(ty), Kind::Proof)
    }

    /// Whether a value of `ty` may have to be used exactly once: a linear
    /// type, or a parameter that may be given one.
    fn may_be_linear(&mut self, ty: crate::Ty) -> bool {
        let ty = self.final_type(ty);
        if let Kind::Param(i) = self.kind(ty) {
            return self
                .f
                .generics
                .get(i as usize)
                .is_some_and(|g| g.maybe_linear);
        }
        self.linear_ty(ty)
    }

    /// RFC 0050 G5: a bare pattern name that binds, where the matched
    /// value is of an enum with a variant of that name, matches anything:
    /// the variant is most likely meant but not in scope.
    fn binding_named_as_variant(&mut self, span: Span, text: &str, path: String) {
        let d = Diagnostic::new(
            codes::BINDING_NAMED_AS_VARIANT,
            format!("`{text}` binds a new name, and does not match the variant `{path}`"),
            span,
            "matches any value",
        )
        .fix(
            format!("write `{path}`, or import the variant, to match it"),
            span,
            path.clone(),
        )
        .help("or give the binding another name");
        self.report(d);
    }

    /// The path of the variant named `text` of the enum `ty` is, outside
    /// the standard library.
    fn variant_named(&self, text: &str, ty: crate::Ty) -> Option<String> {
        let Kind::Adt(id, _) = self.kind(ty) else {
            return None;
        };
        let adt = self.cx.sigs.adts.get(&id)?;
        (adt.kind == AdtKind::Enum
            && adt.variants.iter().any(|v| v.name == text)
            && !self.cx.reader.resolved().world.beside_std(self.f.file))
        .then(|| format!("{}::{text}", adt.name))
    }
}
