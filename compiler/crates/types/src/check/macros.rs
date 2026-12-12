//! Macros (RFC 0016), as far as they are built: expression macros.
//!
//! A macro's body is ordinary code, checked as a function's against the
//! signature as written: `e: Expr<T>` is a value of type `Expr<T>`. A
//! template in it is checked once, here, as an expression; it is a value
//! of type `Expr<U>` for code of type `U`. A splice in a template is the
//! macro's own code again: an `Expr<U>` placed is code of type `U`
//! (`macro.template.opaque`). A use `m!(a, b)` is checked as a call of a
//! function in which each `Expr<T>` is a `T` (`macro.use.call`). No
//! template is typed again at a use.

/// Where the checker is in a template.
pub(super) struct TemplateCx {
    /// the variables of the macro's own code, declared before the template
    pub(super) outer: std::collections::HashSet<u32>,
    /// in the code of a splice, which is the macro's own
    pub(super) in_splice: bool,
}

use super::{Exp, Fcx, exprs, segments};
use crate::codes;
use crate::ty::Kind;
use crate::ty::Ty;
use proverb_resolve::{Def, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};

impl<'c, 'r> Fcx<'c, 'r> {
    /// A template: the code between its backquotes, which is a value of
    /// type `Expr<U>` where the code is an expression of type `U`
    /// (`macro.template`, `macro.value.code`). It is checked here, once.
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
        let Some(expr) = self.cx.reader.resolved().world.lang_item("macros.expr") else {
            return self.error_ty();
        };
        // the type of the code: the `U` of the `Expr<U>` expected
        let inner = match exp {
            None => None,
            Some(e) => {
                let ty = self.shallow(e.ty);
                match self.tys.kind(ty) {
                    Kind::Adt(id, args) if id == expr => Some(Exp {
                        ty: self.tys.list(args)[0],
                        why: e.why.clone(),
                    }),
                    Kind::Var(_) | Kind::Unknown | Kind::Error => None,
                    _ => {
                        let shown = self.show(ty);
                        self.report(
                            Diagnostic::new(
                                codes::MACRO_TEMPLATE_TYPE,
                                format!("a template is code, where `{shown}` is expected"),
                                n.span(),
                                "a value of type `Expr<..>`",
                            )
                            .note("a template of an expression is a value of type `Expr<T>`"),
                        );
                        return self.error_ty();
                    }
                }
            }
        };
        let Some(code) = exprs(n).first().copied() else {
            self.report(Diagnostic::new(
                codes::MACRO_NOT_BUILT,
                "this template holds no expression",
                n.span(),
                "an empty template",
            ));
            return self.error_ty();
        };
        // the code is not the macro's own: its loops and its variables
        // are not the template's
        let outer = self.template.replace(TemplateCx {
            outer: self.locals.keys().copied().collect(),
            in_splice: false,
        });
        let loops = std::mem::take(&mut self.loops);
        let ty = self.check(code, inner.as_ref());
        self.loops = loops;
        self.template = outer;
        let args = self.tys.mk_list(&[ty]);
        self.tys.mk(Kind::Adt(expr, args))
    }

    /// `return` or `?` in a macro, or a `break` or `continue` that no loop
    /// of the template encloses (`macro.template.leave`): a template is
    /// checked once, where the macro is declared, and so cannot leave the
    /// function of a use, which it does not know. An argument is the
    /// user's code and may.
    /// Says whether it reported.
    pub(super) fn template_leaves(&mut self, n: Node<'r>, word: &str) -> bool {
        if self.template.as_ref().is_none_or(|cx| cx.in_splice) {
            return false;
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
        true
    }

    /// `$e` or `$( e )` in a template: `e` is the macro's own code, run
    /// when the macro is used, and its value is placed there
    /// (`macro.template.splice`). An `Expr<U>` is code of type `U`; a value
    /// of a literal type is the literal that builds it.
    pub(super) fn splice(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let Some(code) = exprs(n).first().copied() else {
            return self.error_ty();
        };
        let Some(mut cx) = self.template.take() else {
            // outside a template: resolution or `template` has said so
            return self.check(code, None);
        };
        cx.in_splice = true;
        self.template = Some(cx);
        let loops = std::mem::take(&mut self.loops);
        // what is expected of the placed code is expected of an `Expr` of it
        let expr = self.cx.reader.resolved().world.lang_item("macros.expr");
        let ty = self.check(code, None);
        self.loops = loops;
        if let Some(cx) = &mut self.template {
            cx.in_splice = false;
        }
        let ty = self.shallow(ty);
        let placed = match self.tys.kind(ty) {
            Kind::Adt(id, args) if Some(id) == expr => self.tys.list(args)[0],
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Var(_) => ty,
            Kind::Unknown | Kind::Error => return ty,
            _ => {
                let shown = self.show(ty);
                self.report(
                    Diagnostic::new(
                        codes::MACRO_NOT_PLACEABLE,
                        format!("a value of type `{shown}` cannot be placed in a template"),
                        code.span(),
                        "neither code nor a literal",
                    )
                    .note(
                        "a template places an `Expr`, or a value of a literal type \
                         as the literal that builds it",
                    ),
                );
                return self.error_ty();
            }
        };
        self.expect(code, placed, exp);
        placed
    }

    /// A variable named on the wrong side of a template: one of the
    /// macro's own code inside a template without `$`, or one a template
    /// declares inside a splice (`macro.value.identity`). `false` if so.
    pub(super) fn variable_side(&mut self, name: Node<'r>, decl: u32) -> bool {
        let Some(cx) = &self.template else {
            return true;
        };
        let own = cx.outer.contains(&decl);
        if own == cx.in_splice {
            return true;
        }
        let text = name.text(self.text).to_string();
        let d = if own {
            Diagnostic::new(
                codes::MACRO_VARIABLE_SIDE,
                format!("`{text}` is a variable of the macro's code, named in a template"),
                name.span(),
                "placed with `$`",
            )
            .note("a template is code the macro generates; a value of the macro's own code is placed in it with `$`")
            .fix("place its value", name.span(), format!("${text}"))
        } else {
            Diagnostic::new(
                codes::MACRO_VARIABLE_SIDE,
                format!("`{text}` is a variable the template declares, named in the macro's code"),
                name.span(),
                "exists only in the generated code",
            )
            .note("code after `$` runs when the macro is used, before the code it generates exists")
        };
        self.report(d);
        false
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
        let world = &self.cx.reader.resolved().world;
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
        // an argument for a parameter that is not code is a constant
        // argument (`macro.use.const`): a literal, until constants are
        // evaluated for macros
        let sig = &self.cx.sigs.fns[fid.0 as usize];
        if let Some((written, _)) = &sig.written {
            let expr = world.lang_item("macros.expr");
            for (arg, ty) in args.iter().zip(written) {
                let code = matches!(
                    self.cx.sigs.interner.global_kind(*ty),
                    Kind::Adt(id, _) if Some(id) == expr
                ) || matches!(self.cx.sigs.interner.global_kind(*ty), Kind::Unknown);
                if !code && arg.kind() != K::Lit {
                    self.report(
                        Diagnostic::new(
                            codes::MACRO_NOT_BUILT,
                            "a constant argument of a macro is a literal for now",
                            arg.span(),
                            "not a literal",
                        )
                        .note(
                            "this parameter of the macro is a value, not code: the \
                             compiler needs it when it runs the macro",
                        ),
                    );
                }
            }
        }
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
