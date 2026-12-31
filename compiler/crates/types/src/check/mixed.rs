//! Results with places and owned values beside one another
//! (`fn.accessor.mixed`). A place is not a value, so such a result is taken
//! apart where it is called: by a `let` with a pattern for its parts, by the
//! selection of one part, or by the tail of an accessor with the same result.

use super::*;

/// The number a tuple field selection `e.i` names.
fn selected_part(e: Node<'_>, text: &str) -> Option<usize> {
    let name = e
        .children()
        .skip_while(|c| c.kind() != K::Dot)
        .find(|c| c.kind() == K::Int)?;
    name.text(text).parse().ok()
}

impl<'r> Fcx<'_, 'r> {
    /// `e`, a call perhaps after `&` or `&mut`, stands where the parts of
    /// its result are taken apart.
    pub(super) fn takes_apart(&mut self, e: Node<'r>) {
        let e = match e.kind() {
            K::RefExpr => first_expr(e).unwrap_or(e),
            _ => e,
        };
        let call = outermost_call(e);
        if matches!(call.kind(), K::CallExpr | K::MethodCall) {
            self.taken_apart.push(call.index());
        }
    }

    /// The call `n` is of `f`. A result with a place among other parts is
    /// refused where it would be kept whole.
    pub(super) fn mixed_call(&mut self, n: Node<'r>, f: &'r FnSig) {
        let apart = match self.taken_apart.iter().position(|&c| c == n.index()) {
            Some(at) => {
                self.taken_apart.swap_remove(at);
                true
            }
            None => false,
        };
        if !f.mixed_result() {
            return;
        }
        self.mixed_calls.insert(n.index(), &f.ret_places);
        if apart {
            return;
        }
        let names: Vec<String> = (0..f.ret_places.len()).map(|i| format!("r{i}")).collect();
        let d = Diagnostic::new(
            codes::BORROW_AS_VALUE,
            format!(
                "the result of `{}` holds a place, so it is not kept whole",
                f.name
            ),
            n.span(),
            "taken as one value here",
        )
        .help(format!(
            "take it apart where it is called: `let ({}) = {}(..);`",
            names.join(", "),
            f.name
        ));
        let d = match f.ret_span {
            Some(span) => self.point(d, f.file, span, "a place among its parts".to_string()),
            None => d,
        };
        self.report(d);
    }

    /// The mode of each part of what the checked call `e` returns, if that
    /// is a place beside other parts.
    pub(super) fn mixed_parts(&self, e: Node<'r>) -> Option<&'r [Mode]> {
        let e = match e.kind() {
            K::RefExpr => first_expr(e)?,
            _ => e,
        };
        self.mixed_calls.get(&outermost_call(e).index()).copied()
    }

    /// Whether the selection `e` is of one part of a mixed result, and
    /// whether that part is a place.
    pub(super) fn selects_place(&self, e: Node<'r>) -> Option<bool> {
        let modes = self.mixed_parts(first_expr(e)?)?;
        let part = selected_part(e, self.text)?;
        Some(modes.get(part).is_none_or(|m| *m != Mode::Val))
    }

    /// `ty`, the type of a mixed result, with `()` for each place: what a
    /// pattern that takes the result apart consumes.
    pub(super) fn owned_parts(&mut self, ty: Ty, modes: &[Mode]) -> Ty {
        let ty = self.shallow(ty);
        let Kind::Tuple(l) = self.kind(ty) else {
            return ty;
        };
        let unit = self.unit();
        let parts: Vec<Ty> = self
            .tys
            .list(l)
            .iter()
            .zip(modes)
            .map(|(&t, m)| if *m == Mode::Val { t } else { unit })
            .collect();
        let l = self.tys.mk_list(&parts);
        self.mk(Kind::Tuple(l))
    }

    /// `n` ends the body of an accessor whose result has several parts, and
    /// is no tuple: a call yields them if its own parts are the same ones.
    /// True if there is nothing else to check of it.
    pub(super) fn yielded_parts(&mut self, n: Node<'r>) -> bool {
        let own = &self.f.ret_places;
        let call = outermost_call(n);
        let callee = self
            .selected(call)
            .map(|f| (&f.name, &f.ret_places, f.ret_span, f.file));
        let owned = own.contains(&Mode::Val);
        if !owned && callee.as_ref().is_none_or(|c| !c.1.contains(&Mode::Val)) {
            return false;
        }
        // a place held `&mut` is also one by `&`
        let fits = |modes: &[Mode]| {
            modes.len() == own.len()
                && modes
                    .iter()
                    .zip(own)
                    .all(|(have, want)| have == want || (*have == Mode::Mut && *want == Mode::Shr))
        };
        if callee.as_ref().is_some_and(|c| fits(c.1)) {
            return true;
        }
        let mut d = Diagnostic::new(
            codes::WRONG_MODE,
            format!(
                "`{}` returns places and values in other parts than this",
                self.f.name
            ),
            n.span(),
            "not the same parts",
        )
        .help("return a tuple with each part written out");
        if let Some((name, _, Some(span), file)) = callee {
            d = self.point(d, file, span, format!("what `{name}` returns"));
        }
        self.report(d);
        true
    }

    /// The function the checked call `e` calls, if it is known.
    pub(super) fn selected(&self, e: Node<'r>) -> Option<&'r FnSig> {
        let (_, f, _) = self.calls.iter().rev().find(|c| c.0 == e.index())?;
        Some(&self.cx.sigs.fns[f.0 as usize])
    }
}
