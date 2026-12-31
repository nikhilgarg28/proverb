//! Handles to static data (`types.static.form`).

use proverb_syntax::{Kind as K, Node};

use super::{Exp, Fcx};
use crate::constants::NoValue;
use crate::ty::{Kind, Std, Store, Ty};

impl<'r> Fcx<'_, 'r> {
    /// The type of `n` where it forms a handle: a constant expression or
    /// the name of a static, where a `Static<T>` with `T` known is
    /// expected. None if it does not, and is checked as any other
    /// expression.
    pub(super) fn handle(&mut self, n: Node<'r>, exp: &Exp<'r>) -> Option<Ty> {
        // parentheses hand the expected type on to what stands in them
        if self.logic || n.kind() == K::ParenExpr {
            return None;
        }
        let expected = self.shallow(exp.ty);
        if !matches!(self.kind(expected), Kind::Std(Std::Static, _)) {
            return None;
        }
        let expected = self.zonk(expected);
        let Kind::Std(Std::Static, l) = self.tys.kind(expected) else {
            return None;
        };
        let target = self.tys.at(l, 0);
        if !self.is_closed(target) {
            return None;
        }
        let found = crate::constants::handle(
            &self.cx.reader,
            self.cx.sigs,
            self.tys.local(),
            self.f.owner,
            (self.file, n),
            target,
        );
        match found {
            Ok(None) | Err(NoValue::NotConstant(..) | NoValue::Unsupported) => return None,
            Err(NoValue::NoHandle(_, at)) => {
                self.report(crate::constants::no_handle(at));
                return Some(expected);
            }
            Ok(Some(_)) | Err(NoValue::Stops(..)) => {}
        }
        let reported = self.diags.len();
        // the array that a handle to a slice leads to has a length of its own
        let of = match self.tys.kind(target) {
            Kind::Slice(elem) if n.kind() != K::Lit => {
                let len = self.fresh(super::VarKind::Any);
                self.mk(Kind::Array(elem, len))
            }
            _ => target,
        };
        // a value of the type `Static<T>` may itself be formed from one of `T`
        self.check(
            n,
            Some(&Exp {
                ty: of,
                why: exp.why.clone(),
            }),
        );
        match found {
            Err(NoValue::Stops(_, d)) if self.diags.len() == reported => self.report(*d),
            _ => {}
        }
        self.handles.push(n.index());
        Some(expected)
    }

    /// Whether `t` is one type wherever it is written: no parameter and
    /// nothing still to be inferred is in it.
    fn is_closed(&self, t: Ty) -> bool {
        let kind = self.tys.kind(t);
        !matches!(
            kind,
            Kind::Var(_) | Kind::Param(_) | Kind::Associated(..) | Kind::Error | Kind::Unknown
        ) && kind.parts_all(
            |l| self.tys.list(l).iter().all(|&t| self.is_closed(t)),
            |t| self.is_closed(t),
        )
    }
}
