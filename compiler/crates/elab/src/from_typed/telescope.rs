//! The type of a callee while a call's arguments are read one by one.
//!
//! Each argument's domain is in terms of the arguments before it. Writing
//! an argument into the whole type that remains, for each argument in turn,
//! copies a lemma's statement once for every parameter. So the binders are
//! only passed here, and a part that is read has the arguments written into
//! it in one pass.

use std::borrow::{Borrow, Cow};
use std::sync::Arc;

use proverb_core::chapter13::TmTree;

use super::holes::instantiate_all;

/// What is left of a function type after its first binders. The arguments
/// at the binders passed stay with the caller, which gives all of them,
/// the first binder's first, to each method.
pub(super) struct Telescope<'t> {
    /// What the binders passed leave. None where a type is not known, or
    /// took fewer arguments.
    rest: Option<Cow<'t, TmTree>>,
    /// How many of the binders passed last are still loose in `rest`.
    loose: usize,
}

impl<'t> Telescope<'t> {
    pub(super) fn new(ty: Option<&'t TmTree>) -> Self {
        Telescope {
            rest: ty.map(Cow::Borrowed),
            loose: 0,
        }
    }

    /// `t`, a part of `rest`, at the arguments.
    fn at<A: Borrow<TmTree>>(&self, t: &TmTree, args: &[A]) -> TmTree {
        if self.loose == 0 {
            return t.clone();
        }
        // A domain often names just one argument. Borrow its prefix
        // directly instead of copying all preceding arguments for each one.
        instantiate_all(t, &args[args.len() - self.loose..])
    }

    /// The next binder's domain and body, as they stand in `rest`. A type
    /// that is an argument itself shows its binder once that is written.
    fn binder<A: Borrow<TmTree>>(&mut self, args: &[A]) -> Option<(&TmTree, &TmTree)> {
        if let Some(rest @ TmTree::Bound { .. }) = self.rest.as_deref() {
            self.rest = Some(Cow::Owned(self.at(rest, args)));
            self.loose = 0;
        }
        match self.rest.as_deref() {
            Some(TmTree::Pi { domain, body }) => Some((domain, body)),
            _ => None,
        }
    }

    /// The next parameter as written, before replacing its references to
    /// earlier parameters. A caller can inspect the outer form without
    /// constructing the whole instantiated domain.
    pub(super) fn declared_domain(&self) -> Option<&TmTree> {
        match self.rest.as_deref() {
            Some(TmTree::Pi { domain, .. }) => Some(domain),
            _ => None,
        }
    }

    /// The type of the next argument.
    pub(super) fn domain<A: Borrow<TmTree>>(&mut self, args: &[A]) -> Option<TmTree> {
        self.binder(args)?;
        match self.rest.as_deref() {
            Some(TmTree::Pi { domain, .. }) => Some(self.at(domain, args)),
            _ => None,
        }
    }

    /// Whether the next argument's type is `constant`, which has no parts.
    pub(super) fn takes<A: Borrow<TmTree>>(&mut self, args: &[A], constant: &TmTree) -> bool {
        match self.binder(args) {
            Some((TmTree::Bound { .. }, _)) => self.domain(args).as_ref() == Some(constant),
            Some((domain, _)) => domain == constant,
            None => false,
        }
    }

    /// Go past the next binder. `args` are the arguments before it.
    pub(super) fn pass<A: Borrow<TmTree>>(&mut self, args: &[A]) {
        self.binder(args);
        self.rest = match self.rest.take() {
            Some(Cow::Borrowed(TmTree::Pi { body, .. })) => Some(Cow::Borrowed(&**body)),
            Some(Cow::Owned(TmTree::Pi { body, .. })) => {
                Some(Cow::Owned(Arc::unwrap_or_clone(body)))
            }
            _ => None,
        };
        self.loose += 1;
    }

    pub(super) fn is_known(&self) -> bool {
        self.rest.is_some()
    }

    /// The type of the callee applied to all of `args`.
    pub(super) fn result<A: Borrow<TmTree>>(&self, args: &[A]) -> Option<TmTree> {
        self.rest.as_deref().map(|rest| self.at(rest, args))
    }
}

#[cfg(test)]
mod tests {
    use super::super::holes::instantiate;
    use super::*;

    fn pi(domain: TmTree, body: TmTree) -> TmTree {
        TmTree::Pi {
            domain: Arc::new(domain),
            body: Arc::new(body),
        }
    }

    fn app(f: TmTree, a: TmTree) -> TmTree {
        TmTree::App {
            f: Arc::new(f),
            a: Arc::new(a),
        }
    }

    fn var(x: &str) -> TmTree {
        TmTree::Var { x: x.into() }
    }

    fn bound(i: u32) -> TmTree {
        TmTree::Bound { i }
    }

    /// The same as writing each argument into the whole type in turn: the
    /// domains, the type after every argument, and where the binders end.
    fn agrees(ty: &TmTree, args: &[TmTree]) {
        let mut each = Some(ty.clone());
        let mut lazy = Telescope::new(Some(ty));
        for (i, a) in args.iter().enumerate() {
            let before = &args[..i];
            let domain = match &each {
                Some(TmTree::Pi { domain, .. }) => Some((**domain).clone()),
                _ => None,
            };
            assert_eq!(lazy.domain(before), domain);
            if let Some(domain @ TmTree::Const { .. }) = &domain {
                assert!(lazy.takes(before, domain));
            }
            assert!(!lazy.takes(before, &var("other")));
            each = match each {
                Some(TmTree::Pi { body, .. }) => Some(instantiate(&body, a)),
                _ => None,
            };
            lazy.pass(before);
            assert_eq!(lazy.result(&args[..=i]), each);
            assert_eq!(lazy.is_known(), each.is_some());
        }
    }

    #[test]
    fn arguments_written_once_are_arguments_written_in_turn() {
        let int = TmTree::Const {
            name: "Int".into(),
            levels: vec![],
        };
        // Each domain and the result name every binder before them, one
        // under a binder of its own.
        let ty = pi(
            int.clone(),
            pi(
                app(var("p"), bound(0)),
                pi(
                    pi(bound(1), app(bound(1), bound(2))),
                    app(app(bound(2), bound(1)), pi(bound(0), bound(1))),
                ),
            ),
        );
        // The second argument has a loose binder of the caller's.
        let args = [var("a"), app(var("f"), bound(0)), int.clone()];
        for n in 0..=args.len() {
            agrees(&ty, &args[..n]);
        }
        // more arguments than binders
        agrees(&pi(int.clone(), var("r")), &args);
        // a result that is an argument: a function type gives more binders,
        // and its domain is a constant only once it is written
        let function = pi(int.clone(), bound(0));
        agrees(
            &pi(var("Type"), bound(0)),
            &[function.clone(), var("x"), var("y")],
        );
        agrees(&pi(var("Type"), pi(bound(0), bound(1))), &[int, var("x")]);
    }

    #[test]
    fn an_unknown_type_stays_unknown() {
        let mut ty = Telescope::new(None);
        let none: [TmTree; 0] = [];
        assert_eq!(ty.domain(&none), None);
        ty.pass(&none);
        assert!(!ty.is_known());
        assert_eq!(ty.result(&[var("a")]), None);
    }
}
