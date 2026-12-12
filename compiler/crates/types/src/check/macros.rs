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

use super::{Exp, Fcx, exprs, is_pattern as is_pattern_kind, segments};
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
        if !self.f.is_macro && !self.f.compile_time {
            self.report(
                Diagnostic::new(
                    codes::MACRO_CODE_OUTSIDE,
                    "a template is written only in a function that builds code",
                    n.span(),
                    "code between backquotes",
                )
                .note(
                    "code between backquotes is what a macro generates: it is written in a \
                     `macro fn`, or in a function whose signature names a type of `std::macros`",
                ),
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

    /// `$for p in e { .. }`, `$if c { .. } else { .. }` or `$match v { .. }`
    /// in a template (`macro.template.fill`). The header is the macro's own
    /// code, as a splice's is, and what it binds is a variable of the
    /// macro's code; each body is template code, checked once here. `$for`
    /// and a `$if` without `else` place a statement each, so they stand
    /// where no value is expected.
    pub(super) fn fill(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let word = n.children().nth(1).map(|w| w.kind());
        let parts: Vec<Node<'r>> = n.children().filter(|c| !c.is_token()).collect();
        match word {
            Some(K::For) => {
                let head = parts
                    .iter()
                    .copied()
                    .find(|c| !is_pattern_kind(c.kind()) && c.kind() != K::Block);
                let elem = head.and_then(|h| self.in_macro_code(|cx| cx.for_head(n, h)));
                let before: Vec<u32> = self.locals.keys().copied().collect();
                for p in parts.iter().copied().filter(|c| is_pattern_kind(c.kind())) {
                    let ty = elem.unwrap_or_else(|| self.unknown());
                    self.in_macro_code(|cx| {
                        cx.pattern(p, ty, super::Mode::Val);
                        cx.require_irrefutable(p, ty, "`$for`");
                    });
                }
                self.own_variables(&before);
                if let Some(body) = parts.iter().copied().rfind(|c| c.kind() == K::Block) {
                    let unit = self.unit();
                    self.check(
                        body,
                        Some(&Exp {
                            ty: unit,
                            why: None,
                        }),
                    );
                }
                self.statement_only(n, exp, "`$for` places its body once for each element")
            }
            Some(K::If) => {
                let mut it = parts.iter().copied();
                if let Some(c) = it.next() {
                    let b = self.bool();
                    self.in_macro_code(|cx| cx.check(c, Some(&Exp { ty: b, why: None })));
                }
                let then = it.next();
                let other = it.next();
                match other {
                    None => {
                        if let Some(t) = then {
                            let unit = self.unit();
                            self.check(
                                t,
                                Some(&Exp {
                                    ty: unit,
                                    why: None,
                                }),
                            );
                        }
                        self.statement_only(
                            n,
                            exp,
                            "`$if` without `else` places nothing when its condition is false",
                        )
                    }
                    Some(e) => {
                        let Some(t) = then else {
                            return self.check(e, exp);
                        };
                        // as `if` is checked: the other branch is expected to
                        // be what the first is
                        let a = self.check(t, exp);
                        if matches!(self.kind(a), Kind::Never) {
                            return self.check(e, exp);
                        }
                        let ex = exp.cloned().unwrap_or(Exp { ty: a, why: None });
                        self.check(e, Some(&ex));
                        a
                    }
                }
            }
            _ => {
                let Some(head) = parts.first().copied() else {
                    return self.error_ty();
                };
                let scrutinee = self.in_macro_code(|cx| cx.check(head, None));
                let mut first: Option<Ty> = None;
                let arms: Vec<Node<'r>> =
                    n.children().filter(|c| c.kind() == K::MatchArm).collect();
                for &arm in &arms {
                    let before: Vec<u32> = self.locals.keys().copied().collect();
                    let mut rest = Vec::new();
                    for c in arm.children().filter(|c| !c.is_token()) {
                        if is_pattern_kind(c.kind()) {
                            self.in_macro_code(|cx| cx.pattern(c, scrutinee, super::Mode::Val));
                        } else {
                            rest.push(c);
                        }
                    }
                    // the pattern's variables are the macro code's; a
                    // guard, the expression after `if`, is macro code that
                    // chooses the arm
                    self.own_variables(&before);
                    if arm.child(K::If).is_some() && rest.len() > 1 {
                        let guard = rest.remove(0);
                        let b = self.bool();
                        self.in_macro_code(|cx| cx.check(guard, Some(&Exp { ty: b, why: None })));
                    }
                    let body = rest.last().copied();
                    if let Some(b) = body {
                        let ex = exp.cloned().or(first.map(|ty| Exp { ty, why: None }));
                        let t = self.check(b, ex.as_ref());
                        if first.is_none() && !matches!(self.kind(t), Kind::Never) {
                            first = Some(t);
                        }
                    }
                }
                // the macro's code chooses one arm for every value
                // (`macro.template.fill`, `values.match.exhaustive`)
                self.check_arms(n, scrutinee, &arms);
                match (first, exp) {
                    (Some(t), _) => t,
                    (None, Some(e)) => e.ty,
                    (None, None) => self.unit(),
                }
            }
        }
    }

    /// Checks macro code inside a template: a filler's header.
    fn in_macro_code<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let was = self
            .template
            .as_mut()
            .map(|cx| std::mem::replace(&mut cx.in_splice, true));
        let loops = std::mem::take(&mut self.loops);
        let out = f(self);
        self.loops = loops;
        if let (Some(cx), Some(w)) = (&mut self.template, was) {
            cx.in_splice = w;
        }
        out
    }

    /// The variables declared since `before` are the macro's code's.
    fn own_variables(&mut self, before: &[u32]) {
        let new: Vec<u32> = self
            .locals
            .keys()
            .copied()
            .filter(|d| !before.contains(d))
            .collect();
        if let Some(cx) = &mut self.template {
            cx.outer.extend(new);
        }
    }

    /// `$for` and a `$if` without `else`: `()`, and an error where a value
    /// is expected.
    fn statement_only(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>, why: &str) -> Ty {
        let unit = self.unit();
        if let Some(e) = exp {
            let t = self.shallow(e.ty);
            let fits = match self.tys.kind(t) {
                Kind::Tuple(ts) => self.tys.list(ts).is_empty(),
                Kind::Var(_) | Kind::Unknown | Kind::Error => true,
                _ => false,
            };
            if !fits {
                self.report(
                    Diagnostic::new(
                        codes::MACRO_FILL_POSITION,
                        "this filler stands where one value is expected",
                        n.span(),
                        "may place no code, or more than one",
                    )
                    .note(why.to_string())
                    .help("use it where code repeats, such as among statements; where one value stands, use `$if` with `else` or a `$match` with an arm for every value"),
                );
                return self.error_ty();
            }
        }
        unit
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

    /// Whether the code being checked runs when the program runs: not a
    /// macro's own code, nor a compile-time-only function's, nor a splice
    /// in a template of either (`macro.fn`).
    pub(super) fn code_that_runs(&self) -> bool {
        let own = self.f.is_macro || self.f.compile_time;
        !own || self.template.as_ref().is_some_and(|cx| !cx.in_splice)
    }

    /// A call of a compile-time-only function from code that runs when the
    /// program runs (`macro.fn`).
    pub(super) fn compile_time_call(&mut self, n: Node<'r>, at: Node<'r>, fid: crate::items::FnId) {
        if !self.cx.sigs.fns[fid.0 as usize].compile_time || !self.code_that_runs() {
            return;
        }
        let name = at.text(self.text).to_string();
        self.report(
            Diagnostic::new(
                codes::MACRO_COMPILE_TIME_CALL,
                format!("`{name}` runs only while the program is compiled"),
                n.span(),
                "called in code that runs when the program runs",
            )
            .note(
                "a function whose signature names a type of `std::macros` builds code: \
                 it is called from a macro's code, or from another such function",
            ),
        );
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

impl<'c, 'r> Fcx<'c, 'r> {
    /// Records a call, and whether a macro's own code makes it.
    pub(super) fn record_call(&mut self, n: Node<'r>, fid: crate::items::FnId, targs: Vec<Ty>) {
        if !self.code_that_runs() {
            self.macro_calls.push(n.index());
        }
        self.calls.push((n.index(), fid, targs));
    }

    /// A call that a macro's own code makes, with its final generic
    /// arguments: a type parameter of the macro is opaque to that code, so
    /// it may be given only inside a code type, or to a function that
    /// builds code (`macro.value.type`).
    pub(super) fn opaque_type_arguments(
        &mut self,
        node: u32,
        fid: crate::items::FnId,
        args: &[Ty],
    ) {
        let callee = &self.cx.sigs.fns[fid.0 as usize];
        if callee.compile_time {
            return;
        }
        let name = callee.name.clone();
        let span = self.cx.reader.node(self.file, node).span();
        self.opaque_given(span, &name, args);
    }

    /// The type arguments `args` given to `name` at `span` by a macro's
    /// own code, which must not mention a type parameter of the macro
    /// outside a code type (`macro.value.type`).
    pub(super) fn opaque_given(&mut self, span: proverb_syntax::Span, name: &str, args: &[Ty]) {
        let code = crate::items::code_types(&self.cx.reader.resolved().world);
        let Some(param) = args.iter().find_map(|&a| self.opaque_param(&code, a)) else {
            return;
        };
        let shown = self.f.generics[param as usize].name.clone();
        self.report(
            Diagnostic::new(
                codes::MACRO_OPAQUE_TYPE,
                format!(
                    "`{name}` is given the type parameter `{shown}` while the program is compiled"
                ),
                span,
                format!("this call computes with `{shown}`"),
            )
            .note(
                "the code of a macro builds code with a type parameter but does not look \
                 into it: place it in a template, where the code it builds runs, or pass \
                 it to a function that builds code",
            ),
        );
    }

    /// A type parameter of the function being checked that `t` mentions
    /// outside every code type.
    fn opaque_param(&self, code: &[proverb_resolve::ItemId], t: Ty) -> Option<u32> {
        let list = |l| -> Option<u32> {
            self.tys
                .list(l)
                .to_vec()
                .into_iter()
                .find_map(|t| self.opaque_param(code, t))
        };
        match self.tys.kind(t) {
            Kind::Param(i) => self
                .f
                .generics
                .get(i as usize)
                .is_some_and(|g| g.kind == crate::items::GenericKind::Type)
                .then_some(i),
            Kind::Adt(id, _) if code.contains(&id) => None,
            Kind::Adt(_, l)
            | Kind::Tuple(l)
            | Kind::Std(_, l)
            | Kind::Associated(_, _, l)
            | Kind::Trait(_, l)
            | Kind::Hidden(l, _) => list(l),
            Kind::Array(t, _) | Kind::Slice(t) | Kind::HiddenValue(t) | Kind::Lent(t, _) => {
                self.opaque_param(code, t)
            }
            Kind::Arrow(a, b) | Kind::Equal(a, b) => self
                .opaque_param(code, a)
                .or_else(|| self.opaque_param(code, b)),
            Kind::Any(l, t) | Kind::FnPtr(l, t, _) => {
                list(l).or_else(|| self.opaque_param(code, t))
            }
            _ => None,
        }
    }
}
