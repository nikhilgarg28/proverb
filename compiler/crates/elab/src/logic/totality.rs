//! Declaration-level checks precede abstraction over trait member evidence.
//! Unknown descent is an implementation gap, never an assumed terminating call.
use super::*;
mod cycles;
pub(super) use cycles::check as check_mutual_defaults;

pub(super) fn check_default(cx: &Context<'_>, decl: Node<'_>) -> Result<()> {
    let f = &cx.checked.sigs.fns[cx.function_id().0 as usize];
    if f.owner.is_some() || f.trait_owner.is_none() {
        return Ok(());
    }
    fn unparen(mut node: Node<'_>) -> Node<'_> {
        while node.kind() == K::ParenExpr {
            let Ok(inner) = one(node) else { break };
            node = inner;
        }
        node
    }
    fn self_member(cx: &Context<'_>, node: Node<'_>) -> bool {
        let node = unparen(node);
        matches!(node.kind(), K::PathExpr | K::QualifiedExpr)
            && cx
                .traits
                .method_target(cx, node)
                .ok()
                .flatten()
                .is_some_and(|target| {
                    target.receiver == Receiver::SelfType && target.function == cx.function_id()
                })
    }
    fn unchanged(cx: &Context<'_>, args: &[Node<'_>]) -> bool {
        let params = &cx.checked.sigs.fns[cx.function_id().0 as usize].params;
        args.len() == params.len()
            && args.iter().zip(params).all(|(arg, param)| {
                let arg = unparen(*arg);
                let parts = children(arg);
                arg.kind() == K::PathExpr
                    && parts.len() == 1
                    && parts[0].child(K::Ident).is_some_and(|token| {
                        matches!(resolved_at(cx.resolved, cx.file, token.index()),
                        Some(Def::Local(local)) if local.decl == param.decl)
                    })
            })
    }
    fn walk(cx: &Context<'_>, node: Node<'_>, measured: bool) -> Result<()> {
        if node.kind() == K::CallExpr {
            let nodes = children(node);
            if let Some(target) = nodes.iter().find(|n| n.kind() != K::Args)
                && self_member(cx, *target)
            {
                let args = node.child(K::Args).map(children).unwrap_or_default();
                if !measured && unchanged(cx, &args) {
                    let f = &cx.checked.sigs.fns[cx.function_id().0 as usize];
                    return Err(Box::new(Diagnostic::new(
                        codes::PROOF_NOT_FOUND,
                        format!("logical default `{}` calls itself without smaller arguments", f.name),
                        node.span(), "the recursive call repeats the declaration's inputs",
                    ).also(f.name_span, "this default must terminate even when no implementation selects it")
                    .note("overriding the default does not exempt its declaration from totality checking")
                    .help("use a structurally smaller argument or establish a decreasing measure; decreasing logical recursion still needs compiler support")));
                }
                return Err(unsupported(
                    node,
                    "decreasing recursion in a logical default",
                ));
            }
        }
        if self_member(cx, node) {
            return Err(unsupported(
                node,
                "a recursive logical default used as a value",
            ));
        }
        for child in children(node) {
            walk(cx, child, measured)?;
        }
        Ok(())
    }
    // A measure obligation can also use an impossible path premise. Do not
    // decide it from argument spelling while measure elaboration is absent.
    let measured = decl.children().filter(|n| n.kind() == K::Attr).any(|attr| {
        attr.children()
            .find(|n| n.kind() == K::Ident)
            .is_some_and(|name| name.text(cx.text) == "decreases")
    });
    if let Some(body) = decl.child(K::Block) {
        walk(cx, body, measured)?;
    }
    Ok(())
}
