//! RFC 0050 U2: the parameters and local names that nothing uses. A use is
//! any reference resolution recorded inside the declaration: in its
//! signature, its contract or its body.

use super::{Fcx, Origin};
use crate::codes;
use crate::ty::Kind;
use proverb_resolve::Def;
use proverb_syntax::{Diagnostic, Node};

impl<'c, 'r> Fcx<'c, 'r> {
    pub(super) fn unused_locals(&mut self, decl: Node<'r>) {
        let resolved = self.cx.reader.resolved;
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
        let mut unused: Vec<_> = self
            .locals
            .iter()
            .filter(|(decl, l)| {
                !l.name.starts_with('_')
                    && match l.origin {
                        // a `needs` entry or a proof may be used by a
                        // proof that search finds; elaboration knows
                        Origin::Receiver | Origin::Need | Origin::Result => false,
                        Origin::Param => !fixed,
                        Origin::Let | Origin::Alias | Origin::Match => true,
                    }
                    && used.binary_search(decl).is_err()
            })
            .map(|(_, l)| (l.span, l.name.clone(), l.origin, l.ty))
            .collect();
        unused.sort_by_key(|(span, ..)| span.start);
        for (span, name, origin, ty) in unused {
            // a linear value nothing uses is an error already: it is never
            // consumed
            if self.may_be_linear(ty) || self.implicit(ty) {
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
                Diagnostic::new(
                    codes::UNUSED_LOCAL,
                    format!("`{name}` is never used"),
                    span,
                    "unused name",
                )
                .fix(
                    "begin the name with `_`, or remove it",
                    span,
                    format!("_{name}"),
                )
            };
            self.report(d);
        }
    }

    /// Whether a value of `ty` may be used without being named: a proof,
    /// which search may use, or a permission, which a call may take from
    /// scope.
    fn implicit(&mut self, ty: crate::Ty) -> bool {
        let ty = self.final_type(ty);
        matches!(
            self.kind(ty),
            Kind::Proof
                | Kind::Std(
                    crate::ty::Std::Alive
                        | crate::ty::Std::Deed
                        | crate::ty::Std::Abort
                        | crate::ty::Std::Heap
                        | crate::ty::Std::Globals,
                    _
                )
        )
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
}
