//! Macros (RFC 0016), as far as they are built: a macro whose body is one
//! template of an expression.
//!
//! The template is checked once, where the macro is declared, as the body
//! of a function with the macro's signature in which `e: Expr<T>` is a
//! parameter of type `T` (`macro.template.opaque`): a splice of `e` is a
//! use of that parameter. A use `m!(a, b)` is checked as a call of that
//! function would be (`macro.use.call`). No template is typed again at a
//! use; the typed template is placed there by `typed_out`.

use super::{Exp, Fcx, exprs, segments};
use crate::codes;
use crate::ty::Ty;
use proverb_resolve::{Def, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};

impl<'c, 'r> Fcx<'c, 'r> {
    /// A template: the code between its backquotes, of the type expected
    /// of the template.
    pub(super) fn template(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        if !self.f.is_macro {
            self.report(
                Diagnostic::new(
                    codes::MACRO_CODE_OUTSIDE,
                    "a template is written only in a `macro fn`",
                    n.span(),
                    "code between backquotes",
                )
                .note("code between backquotes is what a macro generates"),
            );
            return self.error_ty();
        }
        let tree = &self.cx.reader.resolved.world.file(self.file).parsed.tree;
        let body: Vec<Node<'r>> = tree
            .node(self.f.node)
            .child(K::Block)
            .map(|b| b.children().filter(|c| !c.is_token()).collect())
            .unwrap_or_default();
        let whole = matches!(body.as_slice(), [only]
            if only.kind() == K::ExprStmt && only.children().any(|c| c.index() == n.index()));
        if !whole {
            self.report(
                Diagnostic::new(
                    codes::MACRO_NOT_BUILT,
                    "the body of a macro is one template for now",
                    n.span(),
                    "a template among other code",
                )
                .note("code that runs when the macro is used is not built yet"),
            );
            return self.error_ty();
        }
        match exprs(n).first() {
            Some(code) => self.check(*code, exp),
            None => {
                self.report(Diagnostic::new(
                    codes::MACRO_NOT_BUILT,
                    "this template holds no expression",
                    n.span(),
                    "an empty template",
                ));
                self.error_ty()
            }
        }
    }

    /// `return` or `?` in a macro, or a `break` or `continue` that no loop
    /// of the template encloses (`macro.template.leave`): a template is
    /// checked once, where the macro is declared, and so cannot leave the
    /// function of a use, which it does not know. An argument is the
    /// user's code and may.
    pub(super) fn template_leaves(&mut self, n: Node<'r>, word: &str) {
        if !self.f.is_macro {
            return;
        }
        self.report(
            Diagnostic::new(
                codes::MACRO_TEMPLATE_LEAVES,
                format!("a template cannot hold `{word}`"),
                n.span(),
                if matches!(word, "break" | "continue") {
                    "would leave a loop around the use of the macro"
                } else {
                    "would leave the function that uses the macro"
                },
            )
            .note(
                "a template is checked once, where the macro is declared, \
                 and does not know the function it is used in",
            )
            .help(format!(
                "write the `{word}` in an argument of the macro, which is the user's code"
            )),
        );
    }

    /// `$e` or `$( e )` in a template: the code `e` stands for.
    pub(super) fn splice(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let Some(code) = exprs(n).first().copied() else {
            return self.error_ty();
        };
        // only a parameter of the macro is code to place, until macros
        // run code of their own
        let parameter = code.kind() == K::PathExpr
            && segments(code).last().is_some_and(|name| {
                matches!(
                    self.cx.reader.def(self.file, name.index()),
                    Some(Def::Local(l)) if self.f.params.iter().any(|p| p.decl == l.decl)
                )
            });
        if !parameter {
            self.report(
                Diagnostic::new(
                    codes::MACRO_NOT_BUILT,
                    "a splice names a parameter of the macro for now",
                    code.span(),
                    "not a parameter",
                )
                .note("code that runs when the macro is used is not built yet"),
            );
            return self.error_ty();
        }
        self.check(code, exp)
    }

    /// `name!( args )` where `name` is not a form of chapter 20: a use of
    /// a macro, checked as a call with the macro's signature.
    pub(super) fn macro_use(&mut self, n: Node<'r>, _exp: Option<&Exp<'r>>) -> Ty {
        let parts = exprs(n);
        let Some((callee, args)) = parts.split_first() else {
            return self.error_ty();
        };
        let Some(last) = segments(*callee).last().copied() else {
            return self.unchecked_args(args);
        };
        let name = last.text(self.text).to_string();
        let item = match self.cx.reader.def(self.file, last.index()) {
            Some(Def::Item(id)) => Some(id),
            // not found: resolution has said so
            None | Some(Def::Unresolved) => return self.unchecked_args(args),
            Some(_) => None,
        };
        let world = &self.cx.reader.resolved.world;
        let fid = item
            .filter(|id| world.item(*id).kind == ItemKind::Macro)
            .and_then(|id| self.cx.sigs.fn_of_item.get(&id).copied());
        let Some(fid) = fid else {
            let noun = item.map_or("local", |id| world.item(id).kind.noun());
            self.report(
                Diagnostic::new(
                    codes::MACRO_USE_FORM,
                    format!("`{name}` is a {noun}, not a macro"),
                    last.span(),
                    "used with `!`",
                )
                .help(format!("call it without the `!`: `{name}(..)`")),
            );
            self.unchecked_args(args);
            return self.error_ty();
        };
        self.call_fn(n, fid, last, args, None)
    }

    /// A macro named where a function is called: `m(a)` for `m!(a)`.
    pub(super) fn macro_called(&mut self, name: Node<'r>, args: &[Node<'r>]) -> Ty {
        let text = name.text(self.text).to_string();
        self.report(
            Diagnostic::new(
                codes::MACRO_USE_FORM,
                format!("`{text}` is a macro, and is used as `{text}!(..)`"),
                name.span(),
                "called as a function",
            )
            .fix("write the `!`", name.span(), format!("{text}!")),
        );
        self.unchecked_args(args);
        self.error_ty()
    }
}
