//! Local checks on runtime expressions of a constant function (const.fn).
use super::*;

impl<'c, 'r> Fcx<'c, 'r> {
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
