//! Fixed expression templates (RFC 0016). Check each template in the scope
//! of its declaration. Its callers only use its indexed signature.
use super::{Cx, Exp, Fcx, FnSig, K, Ty, exprs, first_expr, last_segment};
use crate::codes;
use proverb_resolve::{Def, ItemKind};
use proverb_syntax::{Diagnostic, Node};

fn unsupported(n: Node<'_>) -> Diagnostic {
    Diagnostic::new(
        codes::MACRO_UNSUPPORTED,
        "expected one expression template as the body of this macro",
        n.span(),
        "only fixed expression templates are supported here",
    )
    .help("write one expression between backquotes and use `$name` to splice a parameter")
}

/// Check the staging boundary once. No extra walk over ordinary functions.
/// The normal body checker handles types, argument modes and constraints.
pub(super) fn fixed(cx: &Cx<'_>, f: &FnSig, decl: Node<'_>) -> Result<(), Box<Diagnostic>> {
    let Some(block) = decl.child(K::Block) else {
        return Err(Box::new(unsupported(decl)));
    };
    let mut body = block.children().filter(|c| !c.is_token());
    let Some(template) = body
        .next()
        .filter(|s| s.kind() == K::ExprStmt && s.child(K::Semi).is_none())
        .and_then(|s| s.child(K::TemplateExpr))
    else {
        return Err(Box::new(unsupported(block)));
    };
    if body.next().is_some()
        || f.receiver.is_some()
        || f.ret_span.is_none()
        || decl.child(K::Needs).is_some()
        || decl.child(K::Gives).is_some()
        || decl
            .child(K::Ret)
            .is_some_and(|r| r.child(K::NamedRet).is_some())
    {
        return Err(Box::new(unsupported(decl)));
    }
    let Some(code) = first_expr(template) else {
        return Err(Box::new(unsupported(template)));
    };
    validate(cx, f, code, false, false)
}

fn validate(
    cx: &Cx<'_>,
    f: &FnSig,
    n: Node<'_>,
    local_fn: bool,
    local_loop: bool,
) -> Result<(), Box<Diagnostic>> {
    let exit = match n.kind() {
        K::Splice => return Ok(()),
        K::TemplateExpr => return Err(Box::new(unsupported(n))),
        K::ReturnExpr if !local_fn => Some("return"),
        K::TryExpr if !local_fn => Some("?"),
        K::BreakExpr if !local_loop => Some("break"),
        K::ContinueExpr if !local_loop => Some("continue"),
        K::PathExpr => {
            if let Some(name) = last_segment(n)
                && let Some(Def::Local(binding)) = cx.reader.def(f.file, name.index())
                && f.params.iter().any(|p| p.decl == binding.decl)
            {
                let text = name.text(cx.reader.text(f.file));
                return Err(Box::new(
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        format!("`{text}` stands for code"),
                        name.span(),
                        "a template needs the expression this parameter stands for",
                    )
                    .fix(
                        "splice the parameter",
                        name.span(),
                        format!("${text}"),
                    ),
                ));
            }
            None
        }
        _ => None,
    };
    if let Some(word) = exit {
        return Err(Box::new(
            Diagnostic::new(
                codes::MACRO_EXIT,
                format!("`{word}` would leave the template"),
                n.span(),
                "this exit needs a target inside the template",
            )
            .help("write the exit in an argument at the call site instead"),
        ));
    }
    let nested = matches!(n.kind(), K::ClosureExpr | K::FnItem);
    let is_loop = matches!(n.kind(), K::LoopExpr | K::WhileExpr | K::ForExpr);
    for child in n.children().filter(|c| !c.is_token()) {
        let in_loop = !nested && (local_loop || (is_loop && child.kind() == K::Block));
        validate(cx, f, child, local_fn || nested, in_loop)?;
    }
    Ok(())
}

impl<'c, 'r> Fcx<'c, 'r> {
    pub(super) fn template(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        if self.cx.reader.node(self.f.file, self.f.node).kind() != K::MacroItem {
            self.report(
                Diagnostic::new(
                    codes::MACRO_STAGE,
                    "a template produces code",
                    n.span(),
                    "this function runs when the program runs",
                )
                .help("remove the backquotes to evaluate the expression here"),
            );
            return self.error_ty();
        }
        let Some(code) = first_expr(n) else {
            return self.error_ty();
        };
        self.check(code, exp)
    }

    pub(super) fn splice(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let Some(code) = first_expr(n) else {
            return self.error_ty();
        };
        if code.kind() == K::PathExpr
            && let Some(name) = last_segment(code)
        {
            match self.cx.reader.def(self.file, name.index()) {
                Some(Def::Local(l)) if self.f.params.iter().any(|p| p.decl == l.decl) => {
                    return self.check(code, exp);
                }
                Some(Def::Unresolved) | None => return self.error_ty(),
                _ => {}
            }
        }
        self.report(
            Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                "a fixed splice needs a macro parameter",
                code.span(),
                "this splice computes code",
            )
            .help("splice a parameter directly with `$name`"),
        );
        self.error_ty()
    }

    pub(super) fn macro_use(&mut self, n: Node<'r>) -> Ty {
        let parts = exprs(n);
        let Some((callee, args)) = parts.split_first() else {
            return self.error_ty();
        };
        let Some(name) = last_segment(*callee) else {
            return self.unchecked_args(args);
        };
        let item = match self.cx.reader.def(self.file, name.index()) {
            Some(Def::Item(id)) => Some(id),
            None | Some(Def::Unresolved) => return self.unchecked_args(args),
            Some(_) => None,
        };
        if let Some(id) = item
            && self.cx.reader.item(id).kind == ItemKind::Macro
        {
            if let Some(&fid) = self.cx.sigs.fn_of_item.get(&id) {
                return self.call_fn(n, fid, name, args, None);
            }
            self.report(unsupported(n));
        } else {
            let text = name.text(self.text);
            let mut diag = Diagnostic::new(
                codes::MACRO_USE,
                format!("`{text}` does not name a macro"),
                name.span(),
                "only a macro can be used with `!`",
            );
            if item.is_some_and(|id| self.cx.reader.item(id).kind == ItemKind::Fn)
                && let Some(bang) = n.child(K::Bang)
            {
                diag = diag.fix("call the function", bang.span(), "");
            }
            self.report(diag);
        }
        self.unchecked_args(args);
        self.error_ty()
    }

    pub(super) fn macro_called(&mut self, name: Node<'r>, args: &[Node<'r>]) -> Ty {
        let text = name.text(self.text);
        self.report(
            Diagnostic::new(
                codes::MACRO_USE,
                format!("`{text}` is a macro"),
                name.span(),
                "called as a function",
            )
            .fix("write the `!`", name.span(), format!("{text}!")),
        );
        self.unchecked_args(args);
        self.error_ty()
    }
}
