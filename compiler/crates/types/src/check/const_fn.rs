//! Local checks on runtime expressions of a constant function (const.fn).
use super::*;

impl<'c, 'r> Fcx<'c, 'r> {
    fn block_parameter(&mut self, ty: Ty) -> Option<String> {
        let t = self.final_type(ty);
        match self.kind(t) {
            Kind::Param(_) | Kind::LocalIndex(..) | Kind::LocalTerm(_) | Kind::ValueParam(_) => {
                Some(self.show(t))
            }
            k => k
                .parts(|l| self.tys.list(l))
                .into_iter()
                .find_map(|u| self.block_parameter(u)),
        }
    }

    pub(super) fn check_blocks(&mut self) -> Vec<u32> {
        let mut literals = vec![];
        for ArrayBlock {
            element,
            ty,
            calls,
            logical,
        } in std::mem::take(&mut self.array_blocks)
        {
            let ty = self.final_type(ty);
            let literal =
                calls.is_empty() && crate::literal(&mut self.tys, self.cx.sigs, ty) != Some(false);
            if literal {
                literals.push(element.index());
            }
            let mut problem = None;
            for token in element.subtree().filter(|n| n.is_token()) {
                let Some(Def::Local(local)) = self.cx.reader.def(self.file, token.index()) else {
                    continue;
                };
                if self.locals.contains_key(&local.decl) {
                    problem = Some((
                        token.span(),
                        format!(
                            "a constant array element cannot use the local `{}`",
                            token.text(self.text)
                        ),
                    ));
                    break;
                }
                if !literal && let Some(g) = self.f.generics.iter().find(|g| g.decl == local.decl) {
                    problem = Some((
                        token.span(),
                        format!(
                            "a constant array initializer that runs cannot depend on `{}`",
                            g.name
                        ),
                    ));
                    break;
                }
            }
            if problem.is_none() {
                let result = self.within().array_expression(self.file, element, ty, |i| {
                    self.calls[calls.clone()]
                        .iter()
                        .any(|(node, _, _)| *node == i)
                });
                match result {
                    Ok(()) => {}
                    Err(crate::constants::NoValue::NotConstant(_, d)) => {
                        self.report(*d);
                        continue;
                    }
                    Err(_) => {
                        problem = Some((
                            element.span(),
                            "an array initializer must be a constant expression".into(),
                        ))
                    }
                }
            }
            if literal
                && problem.is_none()
                && let Err(crate::constants::NoValue::Stops(_, d)) =
                    self.within().literal_element(self.file, element, ty)
            {
                self.report(*d);
                continue;
            }
            if !literal && problem.is_none() {
                let args = self.calls[calls]
                    .iter()
                    .flat_map(|(_, _, ts)| ts.iter().copied())
                    .collect::<Vec<_>>();
                if let Some(param) = std::iter::once(ty)
                    .chain(args)
                    .find_map(|u| self.block_parameter(u))
                {
                    problem = Some((
                        element.span(),
                        format!(
                            "a constant array initializer that runs cannot depend on `{param}`"
                        ),
                    ));
                } else if logical {
                    problem = Some((
                        element.span(),
                        "a constant array initializer cannot run in an erased or logical function"
                            .into(),
                    ));
                }
            }
            if let Some((span, message)) = problem {
                self.report(
                    Diagnostic::new(
                        codes::NOT_CONSTANT,
                        message,
                        span,
                        "this value must be known when the program is compiled",
                    )
                    .help("use a constant expression independent of this function's arguments"),
                );
            }
        }
        literals
    }

    pub(super) fn non_const(&mut self, at: Span, operation: &str) {
        self.report(
            Diagnostic::new(
                codes::CONST_FN,
                format!("a `const fn` cannot use {operation}"),
                at,
                "unavailable during compilation",
            )
            .also(self.f.name_span, "declared as a `const fn`")
            .help("move this operation to a runtime function or remove `const`"),
        );
    }

    pub(super) fn const_expression(&mut self, n: Node<'r>) {
        let reason = match n.kind() {
            K::ForExpr => "`for`, which calls iterator methods",
            K::TryExpr | K::TryBlockExpr => "an implicit call to a method of `Try`",
            K::UsingExpr => "`using`, which calls trait methods",
            K::AsmExpr => "assembly",
            K::AssertExpr | K::AssertEqExpr => "an assertion that can print a message",
            _ => return,
        };
        self.non_const(n.span(), reason);
    }

    pub(super) fn const_call(&mut self, at: Node<'r>, id: FnId, callee: &FnSig) {
        // Operators and sequence lengths have their own expression forms.
        // Identify the remaining supplied functions by declaration, even
        // when the source calls one through an alias.
        let std = self.cx.reader.std();
        if ["abort", "mem.size_of", "mem.align_of"].iter().any(|name| {
            std.lang_item(name)
                .is_some_and(|item| self.cx.sigs.fn_of_item.get(&item) == Some(&id))
        }) {
            return;
        }
        let mut d = Diagnostic::new(
            codes::CONST_FN,
            format!("a `const fn` cannot call `{}`", callee.name),
            at.span(),
            "this function is not marked `const`",
        )
        .also(self.f.name_span, "declared as a `const fn`")
        .help("call a `const fn` here or remove `const` from the calling function");
        if callee.file == self.file {
            d = d.also(callee.name_span, "declared here");
        }
        self.report(d);
    }
}
