//! Expression macros (RFC 0016). Check each template in the scope
//! of its declaration. Its callers only use its indexed signature.
use super::{Cx, Exp, Fcx, FnSig, K, Ty, exprs, first_expr, last_segment};
use crate::{codes, items::Mode, ty::Kind};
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
    // Placement substitutes types, but has no substitution for LenKey::Param.
    if let Some(param) = decl.child(K::Generics).and_then(|g| g.child(K::ConstParam)) {
        return Err(stage(
            param,
            "a fixed expression macro cannot have a const parameter",
        ));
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
    if crate::items::subject_initializer(&cx.reader, f.file, n, f).is_some() {
        return Ok(());
    }
    let exit = match n.kind() {
        // A value in `id: $v` is an expression. A splice standing for
        // the label or the whole initializer needs a checked field plan.
        // The ordinary struct checker only consumes named initializers,
        // so it must never receive an unchecked run, even for `Empty {}`.
        K::Splice
            if n.parent().is_some_and(|p| {
                p.kind() == K::StructExpr
                    || (p.kind() == K::FieldInit && p.child(K::Ident).is_none())
            }) =>
        {
            return Err(stage(
                n,
                "a field initializer needs a checked field or sequence",
            ));
        }
        K::Splice => return Ok(()),
        K::TemplateExpr => return Err(Box::new(unsupported(n))),
        K::ImplItem => {
            // A rejected implementation has no registered constructor.
            // Keep its signature error when recovery reaches this walk.
            if let Some((_, original)) = cx.sigs.diags.iter().find(|(file, d)| {
                *file == f.file && d.code == codes::MACRO_STAGE && d.primary.span == n.span()
            }) {
                return Err(Box::new(original.clone()));
            }
            return Err(stage(n, "an expression macro declares no implementation"));
        }
        K::MacroItem => return Err(stage(n, "a template cannot declare a macro")),
        K::DeriveArgs => return Err(stage(n, "an expression template cannot derive traits")),
        K::Attr
            if n.child(K::Ident)
                .is_some_and(|name| name.text(cx.reader.text(f.file)) == "wrap") =>
        {
            return Err(stage(n, "an expression template cannot wrap a declaration"));
        }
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

pub(super) fn stage(n: Node<'_>, message: &str) -> Box<Diagnostic> {
    Box::new(Diagnostic::new(
        codes::MACRO_STAGE,
        message,
        n.span(),
        "this value cannot cross the template boundary",
    ))
}

/// A helper can pass opaque handles and compute on scalar values.
/// The closed set of forms also rules out ambient runtime operations.
fn computation(
    n: Node<'_>,
    expected: bool,
    annotations: &mut Vec<std::ops::Range<u32>>,
    stated: &dyn Fn(u32) -> bool,
    arrays: bool,
    invalid_call: &dyn Fn(Node<'_>) -> Option<Box<Diagnostic>>,
) -> Result<(), Box<Diagnostic>> {
    match n.kind() {
        K::PathPat | K::TupleStructPat | K::StructPat | K::FieldPat | K::RestPat => {}
        K::ForExpr if arrays => {}
        K::IndexExpr => {}
        // Method lookup must run before we know whether this is an
        // integer operation, a handle operation or an unavailable call.
        K::MethodCall => {}
        // Preserve the ordinary provisional callback signature. Check
        // captured reads and the callback expression in this same stage.
        K::ClosureExpr | K::ClosureParam | K::Params | K::CaptureList | K::Capture => {}
        // Capture syntax now parses a local name as a type path. Leave
        // its tokens visible to stage checking, unlike a type annotation.
        K::PathType
            if n.parent().is_some_and(|p| p.kind() == K::Capture)
                && n.child(K::GenericArgs).is_none() => {}
        // Let aliases and shared arguments use the ordinary place checker.
        // Shared functions still have their own signature admission check.
        K::RefExpr
            if n.parent().is_some_and(|p| {
                p.kind() == K::LetStmt || (p.kind() == K::Args && n.child(K::Mut).is_none())
            }) => {}
        K::FieldExpr | K::StructExpr | K::FieldInit | K::ArrayExpr => {}
        K::TemplateExpr if expected => return Ok(()),
        K::TemplateExpr => {
            return Err(Box::new(Diagnostic::new(
                codes::MACRO_STAGE,
                "bind the template with a `let` that states its type",
                n.span(),
                "name the template with a typed `let` before using it here",
            )));
        }
        K::Block
        | K::ExprStmt
        | K::LetStmt
        | K::IdentPat
        | K::WildPat
        | K::TuplePat
        | K::TupleExpr
        | K::LitPat
        | K::TryExpr
        | K::MatchExpr
        | K::MatchArm
        | K::PathExpr
        | K::PathSeg
        | K::CallExpr
        | K::BinExpr
        | K::PrefixExpr
        | K::Args
        | K::IfExpr
        | K::ReturnExpr
        | K::AssignExpr
        | K::LoopExpr
        | K::WhileExpr
        | K::BreakExpr
        | K::ContinueExpr
        | K::CastExpr
        | K::Lit
        | K::ParenExpr => {}
        _ => {
            if n.kind() == K::BangExpr
                && let Some(reason) = invalid_call(n)
            {
                return Err(reason);
            }
            return Err(Box::new(Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                "this expression is not supported while computing code",
                n.span(),
                "expected code, scalar computation, control flow, or a helper call",
            )));
        }
    }
    // Only result branches inherit a written result category. In
    // particular, a call's argument types require later resolution.
    let mut children = n.children().filter(|n| !n.is_token()).peekable();
    while let Some(child) = children.next() {
        if (matches!(n.kind(), K::LetStmt | K::CastExpr)
            && matches!(child.kind(), K::PathType | K::TupleType))
            || (child.kind() == K::GenericArgs
                && child
                    .children()
                    .filter(|n| !n.is_token())
                    .all(|t| t.kind() == K::PathType))
        {
            // A written type is checked by the normal type lowerer. Its
            // names are not values read by the interpreter.
            annotations.push(child.index()..child.end_index());
            continue;
        }
        let direct = match n.kind() {
            K::Block => expected && children.peek().is_none(),
            K::ExprStmt => expected && n.child(K::Semi).is_none(),
            K::ForExpr => expected && child.kind() == K::TemplateExpr,
            K::IfExpr => expected && matches!(child.kind(), K::Block | K::IfExpr),
            K::MatchExpr => expected && child.kind() == K::MatchArm,
            K::MatchArm => expected && children.peek().is_none(),
            K::ParenExpr => expected,
            K::LetStmt => n.child(K::Colon).is_some(),
            K::ReturnExpr => true,
            K::AssignExpr if children.peek().is_none() => first_expr(n)
                .filter(|p| p.kind() == K::PathExpr)
                .and_then(last_segment)
                .is_some_and(|token| stated(token.index())),
            _ => false,
        };
        computation(child, direct, annotations, stated, arrays, invalid_call)?;
    }
    Ok(())
}

pub(crate) fn simple_computation(body: Node<'_>) -> bool {
    computation(body, true, &mut Vec::new(), &|_| false, false, &|_| None).is_ok()
}

/// Read through the body checker so replay sees all transitive
/// initializers. A fixed quote can lower the constant straight to a
/// literal, without a program or a call to the interpreter.
fn checked_constant(cx: &Cx<'_>, def: Def, guest: bool) -> bool {
    let Def::Item(id) = def else { return false };
    let item = cx.reader.item(id);
    if item.kind != ItemKind::Const
        || !cx.sigs.values.get(&id).is_some_and(|&t| {
            matches!(
                cx.sigs.interner.global_kind(t),
                Kind::Bool | Kind::Int(_) | Kind::Char
            ) || (guest && crate::templates::static_text(cx.sigs, t))
        })
    {
        return false;
    }
    let decl = cx.reader.node(item.file, item.node);
    crate::constants::initializer(decl).is_some_and(|init| {
        crate::constants::macro_scalar_source(&cx.reader, cx.sigs, item.file, init)
    })
}

fn data_literal(adt: &crate::AdtSig) -> bool {
    adt.literal
        && !adt.foreign
        && !adt.logical
        && !adt.phantom
        && adt.kind != crate::AdtKind::Union
        && adt.indices.is_empty()
        && adt.fields.iter().all(|f| !f.logical)
        && adt.variants.iter().all(|v| !v.unlisted)
}

/// Private helpers can pass declaration views. They cannot manufacture
/// them or inspect a field as a runtime value.
fn guest_value(
    sigs: &crate::Sigs,
    ty: Ty,
    handles: &[Option<proverb_resolve::ItemId>],
    array: Option<proverb_resolve::ItemId>,
    elements: &[Option<proverb_resolve::ItemId>],
) -> bool {
    match sigs.interner.global_kind(ty) {
        Kind::Adt(id, args) => {
            handles.contains(&Some(id))
                || (Some(id) == array
                    && matches!(sigs.interner.global_list(args), [part]
                    if match sigs.interner.global_kind(*part) {
                        Kind::Adt(item, _) => elements.contains(&Some(item)),
                        Kind::Bool | Kind::Int(_) | Kind::Char => true,
                        _ => false,
                    }))
        }
        Kind::Tuple(parts) => sigs
            .interner
            .global_list(parts)
            .iter()
            .all(|&part| guest_value(sigs, part, handles, array, elements)),
        Kind::Bool | Kind::Int(_) | Kind::Char => true,
        _ => false,
    }
}

pub(super) fn stages(
    cx: &Cx<'_>,
    f: &FnSig,
    decl: Node<'_>,
    computing: bool,
) -> Result<(), Box<Diagnostic>> {
    let sigs = cx.sigs;
    if !computing && sigs.code_helpers.is_empty() {
        return Ok(());
    }
    let resolved = cx.reader.unrecorded();
    let helper = |def| matches!(def, Def::Item(id) if sigs.code_helpers.contains(&id));
    let node = |at| cx.reader.node(f.file, at);
    if !computing {
        let names = &resolved.files[f.file.0 as usize].uses;
        // A placed method still points into the quoted source tree. The
        // producer checks each operand as ordinary code. Do not reclassify
        // its helper references as runtime reads of the method.
        let operand = |at| {
            let mut splice = false;
            for n in std::iter::successors(Some(node(at)), |n| n.parent()) {
                match n.kind() {
                    K::Splice => splice = true,
                    K::TemplateExpr => {
                        if !splice {
                            return false;
                        }
                        if sigs.impl_quote(f.file, n.index()).is_some()
                            || sigs.member_quote(f.file, n.index()).is_some()
                        {
                            return true;
                        }
                        // Nested fills belong to the enclosing quote. An
                        // explicit backquote starts an independent template.
                        if n.child(K::TemplateOpen).is_some() {
                            return false;
                        }
                    }
                    _ => {}
                }
            }
            false
        };
        if let Some(u) = names
            .within(decl.index()..decl.end_index())
            .iter()
            .find(|u| helper(u.def) && !operand(u.at))
        {
            return Err(stage(
                node(u.at),
                "a macro helper can only run while computing code",
            ));
        }
        return Ok(());
    }
    let unsupported = || {
        let d = Diagnostic::new(
            codes::MACRO_UNSUPPORTED,
            "unsupported signature for computing expression code",
            decl.span(),
            "expected value parameters and a supported result type",
        );
        Box::new(d.help(
            "return `Expr<T>` from an expression macro. A helper may also return scalars and tuples",
        ))
    };
    let Some(expr) = resolved.world.lang_item("macros.expr") else {
        return Err(unsupported());
    };
    let handle = |ty| matches!(sigs.interner.global_kind(ty), Kind::Adt(id,_) if id == expr);
    let payload = crate::templates::result_payload(&resolved.world, sigs, f.ret);
    let producer = matches!(sigs.interner.global_kind(payload.unwrap_or(f.ret)),
        Kind::Adt(item, _) if resolved.world.is_lang(item, "macros.impl"));
    let module_entry = resolved.world.record_input(f.file, f.node);
    let is_helper = decl.kind() != K::MacroItem || producer || module_entry;
    let array = resolved.world.lang_item("macros.const_array");
    let name = resolved.world.lang_item("macros.name");
    let stmts = resolved.world.lang_item("macros.fragments");
    let sequence = |id| cx.reader.fragment_alias(id);
    let var = resolved.world.lang_item("macros.var");
    let concat = resolved.world.lang_item("macros.concat");
    let error = resolved.world.lang_item("macros.error");
    let result = resolved.world.lang_item("result");
    let fallible = payload.is_some_and(|ok| handle(ok) || producer || module_entry);
    let options = sigs
        .macro_code
        .get(&(f.file.0, f.node))
        .and_then(|code| code.options(resolved, sigs, f, decl));
    if let Some(id) = options {
        let Some(adt) = sigs.adts.get(&id) else {
            return Err(unsupported());
        };
        let option = resolved.world.lang_item("option");
        // Restrict the current boundary to scalars, unit enums
        // and their standard optional forms.
        if !adt.literal {
            return Err(stage(
                node(f.params.last().unwrap().decl),
                &format!("{} is not Literal", adt.name),
            ));
        }
        if !crate::templates::input_record(sigs, option, adt) {
            return Err(stage(
                node(f.params.last().unwrap().decl),
                "expected a Literal options record with scalars, unit enums, fixed arrays, nested records or optional forms of these",
            ));
        }
        let param = f.params.last().unwrap();
        // A malformed derive argument can stop publication before any
        // producer runs. Do not diagnose a requested implementation as
        // missing in this already rejected batch.
        let blocked = || {
            sigs.diags.iter().any(|(_, d)| !d.is_warning())
                && sigs.member_requests().iter().any(|req| {
                    req.subject == id
                        && matches!(&req.output,
                        Some(crate::items::members::Output::Trait { interface, .. })
                        if Some(*interface) == resolved.world.std_item("cmp", "Structural"))
                })
        };
        if !cx.capture_only && !Fcx::new(cx, f).structural_input(param.ty) && !blocked() {
            return Err(stage(
                node(param.decl),
                &format!("{} is not Structural", adt.name),
            ));
        }
    }
    let subject = resolved
        .world
        .lang_item("macros.struct")
        .filter(|_| is_helper);
    let field = resolved
        .world
        .lang_item("macros.field")
        .filter(|_| is_helper);
    let declaration = resolved
        .world
        .lang_item("macros.decl")
        .filter(|_| is_helper);
    let enumeration = resolved
        .world
        .lang_item("macros.enum")
        .filter(|_| is_helper);
    let choice = resolved
        .world
        .lang_item("macros.trait")
        .filter(|_| is_helper);
    let variant = resolved
        .world
        .lang_item("macros.variant")
        .filter(|_| is_helper);
    let implementation = resolved
        .world
        .lang_item("macros.impl")
        .filter(|_| is_helper);
    let record = resolved
        .world
        .lang_item("macros.record")
        .filter(|_| is_helper);
    let param = resolved
        .world
        .lang_item("macros.param")
        .filter(|_| is_helper);
    let handles = [
        param,
        resolved.world.lang_item("macros.fn").filter(|_| is_helper),
        Some(expr),
        name,
        stmts,
        var.filter(|_| is_helper),
        implementation,
        record,
        resolved
            .world
            .lang_item("macros.generated_enum")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.type")
            .filter(|_| is_helper),
        subject,
        field,
        enumeration,
        declaration,
        variant,
        choice,
        resolved
            .world
            .lang_item("macros.generic")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.binding")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.pattern")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.payload")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.attrs")
            .filter(|_| is_helper),
        resolved
            .world
            .lang_item("macros.some")
            .filter(|_| is_helper),
    ];
    let callback = f.receiver.is_some()
        && proverb_resolve::macro_code::guest_declaration(cx.reader.text(f.file), decl);
    let parameter = |ty| {
        // Helpers pass static text by value within the guest. Entry
        // arguments still need a supported source of constant input.
        (decl.kind() != K::MacroItem && crate::templates::static_text(sigs, ty))
            || (callback
                && matches!(sigs.interner.global_kind(ty), Kind::Adt(key,_) if sigs.adts.get(&key).is_some_and(data_literal)))
            || guest_value(
                sigs,
                ty,
                &handles,
                array,
                &[Some(expr), field, variant, choice, param],
            )
    };
    let result_value = match sigs.interner.global_kind(f.ret) {
        Kind::Adt(id, args) if Some(id) == result => {
            matches!(sigs.interner.global_list(args), [ok, err] if parameter(*ok) && parameter(*err))
        }
        _ => false,
    };
    let function_output = module_entry
        && matches!(sigs.interner.global_kind(f.ret), Kind::Adt(id,_) if resolved.world.is_lang(id,"macros.fn"));
    let helper_result =
        producer || function_output || (is_helper && (parameter(f.ret) || result_value));
    if f.logic
        || f.erase
        || (!f.generics.is_empty()
            && (!f.projected_copy.is_empty()
                || f.bounds
                    .iter()
                    .any(|b| !matches!(sigs.interner.global_kind(b.receiver), Kind::Param(_)))
                || !f.equalities.is_empty()
                || f.generics.iter().any(|g| {
                    g.kind != crate::items::GenericKind::Type || g.default.is_some() || g.logical
                })))
        || (f.receiver.is_some() && !callback)
        || f.ret_mode != Mode::Val
        || !(handle(f.ret) || helper_result || fallible)
        || f.params.iter().enumerate().any(|(i, p)| {
            p.mode != Mode::Val
                || ((options.is_none() || i + 1 != f.params.len()) && !parameter(p.ty))
        })
        || decl.child(K::Attr).is_some()
        || [K::Needs, K::Gives]
            .iter()
            .any(|&k| decl.child(k).is_some())
        || decl
            .child(K::Ret)
            .is_some_and(|r| r.child(K::NamedRet).is_some())
    {
        return Err(unsupported());
    }
    let body = sigs.computation_body(resolved, f).ok_or_else(unsupported)?;
    // An assignment inherits a written category only from the exact
    // binding on its left. In particular, an inner inferred binding may
    // hide an annotated one with the same spelling.
    let stated = |at| {
        let Some(Def::Local(binding)) = cx.reader.def(f.file, at) else {
            return false;
        };
        node(binding.decl)
            .parent()
            .filter(|p| p.kind() == K::IdentPat)
            .and_then(|p| p.parent())
            .is_some_and(|p| p.kind() == K::LetStmt && p.child(K::Colon).is_some())
    };
    let arrays = module_entry
        || fallible
        || options.is_some()
        || [array, subject, enumeration, declaration, record]
            .into_iter()
            .flatten()
            .any(|id| sigs.mentions_code_type(f, id));
    // An evaluation edge to a macro that itself runs code violates
    // macro.fn.tier. Only visit the computation and its splice operands.
    // Quoted calls in generated code do not enter the callee here.
    let invalid_call = |call: Node<'_>| {
        let name = last_segment(first_expr(call)?)?;
        let Def::Item(id) = cx.reader.def(f.file, name.index())? else {
            return None;
        };
        let item = cx.reader.item(id);
        if item.kind != ItemKind::Macro {
            return None;
        }
        let sig = &sigs.fns[sigs.fn_of_item.get(&id)?.0 as usize];
        sigs.computation(sig, cx.reader.node(sig.file, sig.node))?;
        Some(Box::new(
            Diagnostic::new(
                codes::MACRO_STAGE,
                format!("`{}` runs code", name.text(cx.reader.text(f.file))),
                name.span(),
                "a macro cannot evaluate another macro here",
            )
            .help("extract the computation into an ordinary helper function"),
        ))
    };
    let mut annotations = vec![];
    computation(
        decl.child(K::Block).ok_or_else(unsupported)?,
        true,
        &mut annotations,
        &stated,
        arrays,
        &invalid_call,
    )?;
    // Direct field moves consume the receiver. A Var used for that
    // purpose cannot also be introduced as a shared receiver. Aliases
    // through helper parameters are checked at placement by handle.
    let binding = |splice| crate::items::members::local(&cx.reader, f.file, first_expr(splice)?);
    let mut consumed = std::collections::HashSet::new();
    for q in &body.templates {
        use crate::templates::initializers::{self, Operand, Part};
        let quote = node(q.node);
        if quote.child(K::FieldInit).is_none() {
            continue;
        }
        let _ = initializers::visit(quote, |at, part| {
            if matches!(part, Part::Hole(Operand::Variable))
                && let Some(local) = binding(at)
            {
                consumed.insert(local);
            }
            if matches!(part, Part::Receiver)
                && let Some(method) = std::iter::successors(at.parent(), |n| n.parent())
                    .find(|n| n.kind() == K::FnItem)
                && let Some(token) = method
                    .child(K::Params)
                    .and_then(|p| p.child(K::SelfParam))
                    .and_then(|p| p.child(K::SelfLower))
            {
                consumed.insert(token.index());
            }
        });
    }
    for q in &body.templates {
        let quote = node(q.node);
        // A data fragment has no enclosing runtime expression. Its own
        // grammar and the type of every operand are checked in template().
        if let Some(site) = sigs.impl_quote(f.file, q.node) {
            let expected = site.body.fixed_holes();
            if !producer
                || sigs.fns[site.producer.0 as usize].file != f.file
                || sigs.fns[site.producer.0 as usize].node != f.node
                || expected.is_some_and(|len| q.splices.len() != len)
            {
                return Err(stage(
                    quote,
                    "the implementation operands do not match its method header",
                ));
            }
            if let crate::items::generated::MethodBody::Expression { parameters, .. } = &site.body {
                let mut operands = q.splices.iter().copied();
                if let Some(hole) = quote
                    .child(K::ImplItem)
                    .and_then(|i| i.child(K::Generics))
                    .and_then(|g| g.child(K::Splice))
                    && operands.next() != Some(hole.index())
                {
                    return Err(stage(
                        quote,
                        "expected generic parameters before method operands",
                    ));
                }
                for &(at, _) in parameters {
                    if node(at).kind() == K::Splice && operands.next() != Some(at) {
                        return Err(stage(quote, "expected the method parameter operands first"));
                    }
                }
            }
            if let Some(block) = site.body.expression() {
                let block = node(block);
                if let Some(receiver) = block
                    .parent()
                    .and_then(|m| m.child(K::Params))
                    .and_then(|p| p.child(K::SelfParam))
                    && let Some(borrow) = receiver.child(K::Amp)
                    && let Some(local) = receiver
                        .child(K::Splice)
                        .and_then(binding)
                        .or_else(|| receiver.child(K::SelfLower).map(|token| token.index()))
                    && consumed.contains(&local)
                {
                    return Err(Box::new(
                        Diagnostic::new(
                            codes::MACRO_STAGE,
                            "this declaring template needs a fixed implementation",
                            borrow.span(),
                            "a field move requires a receiver passed by value",
                        )
                        .help(
                            "pass the receiver by value or compute each field from a shared borrow",
                        ),
                    ));
                }
                validate(cx, f, block, false, false)?;
            }
        } else if quote.children().any(|n| n.kind().is_type_node()) {
            // The type operand is checked against its category in template().
        } else if quote.child(K::GenericParam).is_some() {
            // The parameter quote checked its names and resolved bounds.
        } else if sigs.member_quote(f.file, q.node).is_some() {
            // Function bodies have their own scopes and ordinary body jobs.
        } else if quote.child(K::MatchArm).is_some() {
            for arm in quote.children().filter(|n| n.kind() == K::MatchArm) {
                validate(cx, f, arm, false, false)?;
            }
        } else if let Some(code) = first_expr(quote) {
            validate(cx, f, code, false, false)?;
        } else if quote
            .children()
            .any(|n| !n.is_token() && n.kind() != K::FieldInit)
        {
            return Err(unsupported());
        }
        for &splice in &q.splices {
            let code = first_expr(node(splice)).ok_or_else(unsupported)?;
            computation(
                code,
                is_fill(code),
                &mut annotations,
                &stated,
                arrays,
                &invalid_call,
            )?;
        }
        let inside = quote.index()..quote.end_index();
        for u in &q.generated {
            // A written type parameter is still abstract in the quote.
            // Only a value declared outside needs a splice.
            if u.def == Def::Item(expr)
                || matches!(u.def, Def::Item(id) if Some(id) == concat || Some(id) == name || Some(id) == error || sequence(id) || Some(id) == var)
                || helper(u.def)
                || matches!(u.def, Def::Local(l) if !inside.contains(&l.decl)
                    && !q.bindings.contains(&l.decl)
                    && !(l.type_namespace && f.generics.iter().any(|g| g.decl == l.decl)))
            {
                return Err(stage(node(u.at), "splice code into the template with `$`"));
            }
        }
    }
    annotations.sort_unstable_by_key(|a| a.start);
    for u in &body.evaluation {
        if let Def::Local(l) = u.def
            // A quoted receiver is bound at the operand of a splice,
            // which is otherwise classified as an evaluation site.
            && (body.in_template(l.decl)
                || producer && l.kind == proverb_resolve::LocalKind::SelfValue
                    && !matches!(cx.reader.def(f.file, l.decl), Some(Def::Local(outer))
                        if !body.in_template(outer.decl)))
        {
            return Err(stage(
                node(u.at),
                "a template local exists only in the generated code",
            ));
        }
        if !matches!(u.def, Def::Local(_) | Def::Module(_) | Def::Unresolved) && !helper(u.def) {
            let i = annotations.partition_point(|a| a.end <= u.at);
            if annotations.get(i).is_some_and(|a| a.contains(&u.at)) {
                continue;
            }
            // Type annotations were handled above. An Impl value is
            // opaque and can only originate in a checked quotation.
            if matches!(u.def, Def::Item(id) if Some(id) == implementation) {
                return Err(stage(
                    node(u.at),
                    "an implementation value must come from a template",
                ));
            }
            // Option patterns on a collected argument are resolved
            // against the standard enum, never a variant's spelling.
            if matches!(u.def,Def::Variant(id,_)|Def::Item(id) if resolved.world.is_lang(id,"macros.mode"))
            {
                continue;
            }
            if arrays
                && matches!(u.def, Def::Variant(id, _) if resolved.world.lang_item("option") == Some(id))
            {
                continue;
            }
            let intrinsic =
                |id| sequence(id) || Some(id) == var || Some(id) == name || Some(id) == error;
            if matches!(u.def, Def::Variant(id,_) | Def::Item(id) if Some(id) == result)
                || matches!(u.def, Def::Item(id) if Some(id) == concat || intrinsic(id))
            {
                continue;
            }
            // A member's owner is known before checking. Private
            // lowering verifies the selected standard method itself.
            let static_owner = |def| {
                matches!(def, Def::Builtin(i)
                if proverb_resolve::names::BUILTIN[i as usize].0 == "Static")
            };
            if (u.def == Def::Member || static_owner(u.def))
                && let Some(path) = node(u.at).parent().and_then(|n| n.parent())
                && path
                    .children()
                    .filter(|c| c.kind() == K::PathSeg)
                    .filter_map(|s| s.child(K::Ident))
                    .filter_map(|token| cx.reader.def(f.file, token.index()))
                    .any(|def| {
                        matches!(def, Def::Item(id) if intrinsic(id))
                            || static_owner(def)
                                && path.parent().is_some_and(|p| p.kind() == K::CallExpr)
                    })
            {
                continue;
            }
            if let Def::Item(id) | Def::Variant(id, _) = u.def
                && (sigs.adts.get(&id).is_some_and(data_literal)
                    || crate::templates::guest_record(resolved, id))
            {
                continue;
            }
            if !checked_constant(cx, u.def, true)
                && crate::templates::ordinary::function(resolved, sigs, u.def, node(u.at))?
                    .is_none()
            {
                // Code helpers can transport an abstract index. An ordinary
                // function cannot run on that index during code generation.
                if matches!(u.def, Def::Item(id) if resolved.world.item(id).kind == proverb_resolve::ItemKind::Fn)
                    && let Some(segment) = node(u.at).parent()
                    && let Some(args) = segment.child(K::GenericArgs)
                    && let Some(arg) = args.subtree().find(|n| {
                        n.kind() == K::Ident && matches!(cx.reader.def(f.file, n.index()),
                            Some(Def::Local(l)) if l.type_namespace && f.generics.iter().any(|g| g.decl == l.decl))
                    })
                {
                    let parameter = arg.text(&resolved.world.file(f.file).text);
                    return Err(Box::new(Diagnostic::new(
                        codes::MACRO_STAGE,
                        format!("this call computes with the type parameter `{parameter}`"),
                        arg.span(),
                        "the concrete type is unavailable during macro evaluation",
                    ).help("put the call inside a template to run it in the generated code")));
                }
                return Err(stage(
                    node(u.at),
                    "expected a checked scalar function, a code helper or a code value",
                ));
            }
        }
    }
    Ok(())
}

// A conditional in `$(...)` is ordinary macro code. A fill carries
// the dollar on the conditional itself and gives its arms a category.
fn is_fill(code: Node<'_>) -> bool {
    matches!(code.kind(), K::IfExpr | K::MatchExpr | K::ForExpr) && code.child(K::Dollar).is_some()
}

impl<'c, 'r> Fcx<'c, 'r> {
    pub(super) fn statement_code(&mut self) -> Ty {
        let Some(expr) = self.cx.reader.std().lang_item("macros.expr") else {
            return self.error_ty();
        };
        let unit = self.unit();
        let args = self.tys.mk_list(&[unit]);
        self.mk(Kind::Adt(expr, args))
    }

    pub(super) fn opaque_type(&self, ty: Ty) -> bool {
        self.computing_code
            && matches!(self.kind(self.shallow(ty)), Kind::Adt(id, _) if self.cx.reader.is_lang(id, "macros.type"))
    }

    pub(super) fn computing_name(&self, ty: Ty) -> bool {
        self.computing_code
            && matches!(self.tys.kind(self.shallow(ty)), Kind::Adt(id, _)
            if self.cx.reader.std().lang_item("macros.name") == Some(id))
    }

    /// A name placed in an expression has exactly the borrowing
    /// behavior of a written string literal, including under parentheses.
    pub(super) fn text_splice(&self, n: Node<'r>) -> bool {
        self.computing_code
            && n.kind() == K::Splice
            && first_expr(n).is_some_and(|code| {
                self.exprs
                    .iter()
                    .rev()
                    .find(|(i, _)| *i == code.index())
                    .is_some_and(|&(_, ty)| self.computing_name(ty))
            })
    }

    pub(super) fn variable_splice(&self, n: Node<'r>) -> bool {
        self.computing_code
            && n.kind() == K::Splice
            && first_expr(n)
                .and_then(|code| self.exprs.iter().rev().find(|(at, _)| *at == code.index()))
                .is_some_and(|&(_, ty)| {
                    matches!(self.tys.kind(self.shallow(ty)), Kind::Adt(id, _)
                    if self.cx.reader.std().lang_item("macros.var") == Some(id)
                        || self.cx.reader.is_lang(id, "macros.payload"))
                })
    }

    // A shared argument may be an opened expression. Placement still
    // has to find a live place with the promised type.
    pub(super) fn witness_splice(&self, n: Node<'r>) -> bool {
        self.computing_code
            && n.kind() == K::Splice
            && first_expr(n)
                .and_then(|code| self.exprs.iter().rev().find(|(at, _)| *at == code.index()))
                .is_some_and(|&(_, ty)| {
                    crate::items::members::expression_scope(
                        self.cx.reader.std(),
                        &self.tys.view(),
                        self.shallow(ty),
                    )
                    .is_some()
                })
    }

    pub(super) fn runtime_concat(&mut self, n: Node<'r>) -> Ty {
        self.report(*stage(n, "`concat` can only run while computing code"));
        self.error_ty()
    }

    pub(super) fn erased_index(&self, ty: Ty) -> bool {
        matches!(self.tys.kind(self.shallow(ty)), Kind::Adt(id, _)
            if self.cx.reader.std().lang_item("macros.any") == Some(id))
    }

    // This is a one-way coercion on handles only. Unification stays
    // invariant, including inside arrays and in ordinary generic calls.
    pub(super) fn forget_index(&self, found: Ty, expected: Ty) -> bool {
        self.code_index(expected)
            .is_some_and(|ty| self.erased_index(ty))
            && self.code_index(found).is_some()
    }

    pub(super) fn code_index(&self, ty: Ty) -> Option<Ty> {
        if let Kind::Adt(id, args) = self.tys.kind(self.shallow(ty))
            && self.cx.reader.std().lang_item("macros.expr") == Some(id)
        {
            return self.tys.list(args).first().copied();
        }
        None
    }

    pub(super) fn element_list(&self, ty: Ty) -> bool {
        self.fragment_list(ty, "macros.elem")
    }

    pub(super) fn fragment_list(&self, ty: Ty, tag_lang: &str) -> bool {
        let std = self.cx.reader.std();
        matches!(self.kind(self.shallow(ty)), Kind::Adt(id,args)
            if std.lang_item("macros.fragments") == Some(id)
            && matches!(self.tys.list(args), [tag] if matches!(self.kind(self.shallow(*tag)), Kind::Adt(item,_) if std.lang_item(tag_lang)==Some(item))))
    }

    fn initializers(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        use crate::templates::initializers::{self, Operand, Part};
        let std = self.cx.reader.std();
        let (Some(sequence), Some(init)) = (
            std.lang_item("macros.fragments"),
            std.lang_item("macros.init"),
        ) else {
            self.report(*stage(n, "expected the initializer sequence type"));
            return self.error_ty();
        };
        let empty = self.tys.mk_list(&[]);
        let tag = self.mk(Kind::Adt(init, empty));
        let args = self.tys.mk_list(&[tag]);
        let ty = self.mk(Kind::Adt(sequence, args));
        self.expect(n, ty, exp);
        let field = std.lang_item("macros.field");
        let var = std.lang_item("macros.var");
        let result = initializers::visit(n, |at, part| {
            if matches!(part, Part::Receiver)
                && !matches!(last_segment(at).and_then(|n| self.cx.reader.def(self.file,n.index())),
                    Some(Def::Local(l)) if l.kind == proverb_resolve::LocalKind::SelfValue)
            {
                self.report(*stage(at, "expected the method receiver"));
            }
            if matches!(part, Part::Expression) {
                let Some(rhs) = at.children().filter(|v| !v.is_token()).nth(1) else {
                    return;
                };
                // visit has already checked the spliced label. A direct
                // splice in this position is the value, never another label.
                if rhs.kind() != K::Splice
                    && let Err(error) = validate(self.cx, &self.f, rhs, false, false)
                {
                    self.report(*error);
                    return;
                }
                // The hidden result is sealed in an initializer. Its concrete
                // destination type is checked when the sequence is placed.
                let previous = self.field_quote.replace(n.span());
                let outer = self.stored_element.replace(rhs.index());
                self.check(rhs, None);
                self.stored_element = outer;
                self.field_quote = previous;
                return;
            }
            let Part::Hole(role) = part else { return };
            let Some(value) = first_expr(at) else {
                self.report(*stage(at, "expected a splice value"));
                return;
            };
            let hole = self.check(value, None);
            let kind = self.kind(self.shallow(hole));
            let label = match role {
                Operand::Field if matches!(kind,Kind::Adt(item,_) if Some(item)==field) => return,
                Operand::Variable if matches!(kind,Kind::Adt(item,_) if Some(item)==var) => return,
                Operand::Sequence => {
                    self.expect(value, hole, Some(&Exp { ty, why: None }));
                    return;
                }
                Operand::Field => "expected a field handle",
                Operand::Variable => "expected a variable handle",
            };
            self.report(*stage(at, label));
        });
        if let Err(at) = result {
            self.report(*stage(
                at,
                "expected a field initializer or initializer sequence",
            ));
            return self.error_ty();
        }
        self.end_opened(n.span(), ty, n.span());
        ty
    }

    /// Literal entries and computed sequences may alternate. Both
    /// mixed lists and all-splice lists admit the same singleton kinds.
    fn splice_entry(&mut self, value: Node<'r>, singleton: &str, expected: &Exp<'r>) {
        let ty = self.check(value, None);
        if !matches!(self.kind(self.shallow(ty)), Kind::Adt(id, _) if self.cx.reader.is_lang(id, singleton)
            || (singleton=="macros.record" && ["macros.generated_enum", "macros.fn", "macros.impl"].iter().any(|key|self.cx.reader.is_lang(id,key))))
        {
            self.expect(value, ty, Some(expected));
        }
    }

    /// The header pass has reserved the method. Its explicit holes are
    /// expressions in the producer's scope. Check them before erasure.
    fn member_operands(
        &mut self,
        n: Node<'r>,
        members: &[crate::items::members::Member],
        sequence: Option<&Exp<'r>>,
    ) {
        let std = self.cx.reader.std();
        let (Some(name), Some(field)) =
            (std.lang_item("macros.name"), std.lang_item("macros.field"))
        else {
            self.report(*stage(n, "expected the name and field types"));
            return;
        };
        let empty = self.tys.mk_list(&[]);
        let name = self.mk(Kind::Adt(name, empty));
        let field = self.mk(Kind::Adt(field, empty));
        for member in members {
            if let crate::items::members::Declaration::Attach {
                target, methods, ..
            } = &member.declaration
            {
                let Some(record) = std.lang_item("macros.record") else {
                    self.report(*stage(n, "expected a generated record"));
                    return;
                };
                let ty = self.mk(Kind::Adt(record, empty));
                self.check(
                    self.cx.reader.node(self.file, *target),
                    Some(&Exp { ty, why: None }),
                );
                self.member_operands(n, methods, sequence);
                continue;
            }
            if let crate::items::members::Declaration::Splice(at) = member.declaration {
                let Some(expected) = sequence else {
                    self.report(*stage(n, "a splice needs a declaration sequence"));
                    return;
                };
                let value = self.cx.reader.node(self.file, at);
                let singleton = if self.fragment_list(expected.ty, "macros.field") {
                    "macros.field"
                } else if self.fragment_list(expected.ty, "macros.variant") {
                    "macros.variant"
                } else {
                    "macros.record"
                };
                self.splice_entry(value, singleton, expected);
                continue;
            }
            if let Some(at) = member.name {
                self.check(
                    self.cx.reader.node(self.file, at),
                    Some(&Exp {
                        ty: name,
                        why: None,
                    }),
                );
            }
            if let crate::items::members::Declaration::Constant { operand, .. }
            | crate::items::members::Declaration::Forwarded {
                operand: Some(operand),
                ..
            } = member.declaration
            {
                let ty = self.mk(Kind::Int(crate::IntTy::Usize));
                self.check(
                    self.cx.reader.node(self.file, operand),
                    Some(&Exp { ty, why: None }),
                );
            }
            for &at in member.choice_operands() {
                let operand = self.cx.reader.node(self.file, at);
                let (Some(array), Some(choice)) = (
                    std.lang_item("macros.const_array"),
                    std.lang_item("macros.trait"),
                ) else {
                    self.report(*stage(n, "expected a list of traits"));
                    return;
                };
                let element = self.mk(Kind::Adt(choice, empty));
                let args = self.tys.mk_list(&[element]);
                let ty = self.mk(Kind::Adt(array, args));
                self.check(operand, Some(&Exp { ty, why: None }));
            }
            for &at in &member.fields {
                let operand = self.cx.reader.node(self.file, at);
                if matches!(
                    member.declaration,
                    crate::items::members::Declaration::Record(_)
                ) {
                    let Some(sequence) = std.lang_item("macros.fragments") else {
                        self.report(*stage(n, "expected a field sequence"));
                        return;
                    };
                    let element = if operand
                        .parent()
                        .and_then(|p| p.parent())
                        .is_some_and(|p| p.kind() == K::VariantList)
                    {
                        let Some(tag) = std.lang_item("macros.variant") else {
                            return;
                        };
                        self.mk(Kind::Adt(tag, empty))
                    } else {
                        field
                    };
                    let args = self.tys.mk_list(&[element]);
                    let ty = self.mk(Kind::Adt(sequence, args));
                    self.check(operand, Some(&Exp { ty, why: None }));
                    continue;
                }
                let ty = self.check(operand, None);
                if matches!(
                    member.declaration,
                    crate::items::members::Declaration::Function(_)
                ) && operand
                    .parent()
                    .and_then(|field| field.parent())
                    .and_then(|splice| splice.parent())
                    .is_some_and(|n| n.kind() == K::MacroType)
                    && matches!(self.kind(ty), Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.struct") || self.cx.reader.is_lang(id,"macros.record"))
                {
                    continue;
                }
                if !matches!(self.kind(ty),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.some"))
                {
                    self.expect(
                        operand,
                        ty,
                        Some(&Exp {
                            ty: field,
                            why: None,
                        }),
                    );
                }
            }
        }
    }

    fn implementation_quote(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        let ty = crate::templates::result_payload(self.cx.reader.std(), self.cx.sigs, self.sig.ret)
            .unwrap_or(self.sig.ret);
        let Some(site) = self.cx.sigs.impl_quote(self.file, n.index()) else {
            return self.error_ty();
        };
        if let crate::items::generated::MethodBody::Expression {
            parameters,
            block,
            result,
            mode,
            places,
        } = &site.body
        {
            if let Some(hole) = n
                .child(K::ImplItem)
                .and_then(|i| i.child(K::Generics))
                .and_then(|g| g.child(K::Splice))
            {
                let Some(operand) = first_expr(hole) else {
                    return self.error_ty();
                };
                let found = self.check(operand, None);
                if !self.fragment_list(found, "macros.generic") {
                    self.report(*stage(
                        hole,
                        "expected a Generics sequence for the implementation",
                    ));
                }
            }
            if let Some(at) = site.result_count {
                let hole = self.cx.reader.node(self.file, at);
                let Some(operand) = first_expr(hole) else {
                    return self.error_ty();
                };
                let ty = self.mk(Kind::Int(crate::IntTy::Usize));
                self.check(operand, Some(&Exp { ty, why: None }));
                if self.keeps(hole) {
                    self.exprs.push((hole.index(), ty));
                }
            }
            // Header operands precede body operands in the resolver's
            // splice order, even when a parameter is never read.
            for &(at, ty) in parameters {
                let token = self.cx.reader.node(self.file, at);
                if token.kind() == K::Splice {
                    self.check(token, Some(&Exp { ty, why: None }));
                    continue;
                }
                let param = token.parent().unwrap();
                // A proof domain sees the preceding method binders.
                if let Some(pt) = param.proof_annotation() {
                    // Self in the quoted signature is the subject of the
                    // implementation, even for a method without a receiver.
                    let subject = self.mk(Kind::Param(0));
                    let previous = self.f.to_mut().self_ty.replace(subject);
                    self.propositions(pt);
                    self.f.to_mut().self_ty = previous;
                }
                let receiver = token.kind() == K::SelfLower;
                let mode = if receiver {
                    Mode::Shr
                } else {
                    param
                        .children()
                        .find(|n| n.kind().is_type_node())
                        .map_or(Mode::Val, |t| crate::items::mode_of(t).0)
                };
                self.locals.insert(
                    at,
                    super::Local {
                        name: token.text(self.text).into(),
                        ty,
                        mode,
                        span: token.span(),
                        mutable: mode == Mode::Mut || param.child(K::Mut).is_some(),
                        deferred: false,
                        origin: if receiver {
                            super::Origin::Receiver
                        } else {
                            super::Origin::Param
                        },
                    },
                );
            }
            // Check every splice in the producer's lexical scope. Only
            // the result convention belongs to the quoted method. This
            // sends its tails through the ordinary yielded-place rules.
            let accessor = (*mode != Mode::Val).then(|| {
                let f = self.f.to_mut();
                let previous = (f.ret_mode, std::mem::take(&mut f.ret_places));
                f.ret_mode = *mode;
                f.ret_places.clone_from(places);
                previous
            });
            let method_block = self.cx.reader.node(self.file, *block);
            let method = method_block.parent().unwrap();
            if super::needs_evidence(method) {
                self.push_return_tails(method_block);
            }
            let outer = std::mem::replace(&mut self.result, true);
            let expected = Exp {
                ty: *result,
                why: None,
            };
            if method.child(K::Logic).is_some() {
                self.logical(|s| s.check_quote_body(n, method_block, Some(&expected)));
            } else {
                self.check_quote_body(n, method_block, Some(&expected));
            }
            self.result = outer;
            if let Some((mode, places)) = accessor {
                let f = self.f.to_mut();
                f.ret_mode = mode;
                f.ret_places = places;
            }
            self.expect(n, ty, exp);
            return ty;
        }
        if matches!(site.body, crate::items::generated::MethodBody::Methods(_)) {
            if let Some(methods) = self.cx.sigs.member_quote(self.file, n.index()) {
                self.member_operands(n, methods, None);
            }
            self.expect(n, ty, exp);
            return ty;
        }
        if matches!(site.body, crate::items::generated::MethodBody::Members) {
            let std = self.cx.reader.std();
            let (Some(sequence), Some(tag)) = (
                std.lang_item("macros.fragments"),
                std.lang_item("macros.fn"),
            ) else {
                self.report(*stage(n, "expected an item sequence"));
                return self.error_ty();
            };
            let empty = self.tys.mk_list(&[]);
            let tag = self.mk(Kind::Adt(tag, empty));
            let args = self.tys.mk_list(&[tag]);
            let list = self.mk(Kind::Adt(sequence, args));
            let Some(value) = n
                .child(K::ImplItem)
                .and_then(|i| i.child(K::ItemList))
                .and_then(|l| l.child(K::Splice))
                .and_then(first_expr)
            else {
                self.report(*stage(n, "expected a member list"));
                return self.error_ty();
            };
            self.check(
                value,
                Some(&Exp {
                    ty: list,
                    why: None,
                }),
            );
            self.expect(n, ty, exp);
            return ty;
        }
        let implicit = site.body.implicit();
        let Kind::Adt(_, subject_args) = self.kind(ty) else {
            return self.error_ty();
        };
        let std = self.cx.reader.std();
        let (Some(var), Some(init), Some(sequence)) = (
            std.lang_item("macros.var"),
            std.lang_item("macros.init"),
            std.lang_item("macros.fragments"),
        ) else {
            self.report(*stage(n, "expected a receiver and an initializer list"));
            return self.error_ty();
        };
        let receiver = self.mk(Kind::Adt(var, subject_args));
        let no_args = self.tys.mk_list(&[]);
        let tag = self.mk(Kind::Adt(init, no_args));
        let args = self.tys.mk_list(&[tag]);
        let list = self.mk(Kind::Adt(sequence, args));
        let mut holes = n.subtree().filter(|q| q.kind() == K::Splice);
        for expected in implicit
            .is_none()
            .then_some(receiver)
            .into_iter()
            .chain([list])
        {
            let Some(value) = holes.next().and_then(first_expr) else {
                self.report(*stage(n, "expected a receiver and an initializer list"));
                return self.error_ty();
            };
            self.check(
                value,
                Some(&Exp {
                    ty: expected,
                    why: None,
                }),
            );
        }
        self.expect(n, ty, exp);
        ty
    }

    pub(super) fn template(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        if self.computing_code {
            if let Some(operand) = n.children().find(|n| n.kind().is_type_node()) {
                let Some(id) = self.cx.reader.std().lang_item("macros.type") else {
                    return self.error_ty();
                };
                if !crate::items::closed_type(&self.cx.reader, self.file, operand) {
                    self.report(*stage(operand, "expected a closed type template"));
                    return self.error_ty();
                }
                // Retain the actual type in the checked body. Only its
                // opaque index is available to the computation.
                let shape = self.lower(operand);
                self.exprs.push((operand.index(), shape));
                let empty = self.tys.mk_list(&[]);
                let ty = self.mk(Kind::Adt(id, empty));
                self.expect(n, ty, exp);
                return ty;
            }
            if self.cx.sigs.impl_quote(self.file, n.index()).is_some() {
                return self.implementation_quote(n, exp);
            }
            if n.parent().is_some_and(crate::templates::array_fill) {
                let Some((handle, elem)) = exp.and_then(|e| Some((e.ty, self.code_index(e.ty)?)))
                else {
                    self.report(*stage(n, "an array fill needs an element type"));
                    return self.error_ty();
                };
                for value in exprs(n) {
                    self.check(
                        value,
                        Some(&Exp {
                            ty: elem,
                            why: None,
                        }),
                    );
                }
                return handle;
            }
            if crate::templates::empty_quote(n) {
                if let Some(expected) = exp
                    && let Kind::Adt(id, _) = self.kind(self.shallow(expected.ty))
                    && self.cx.reader.std().lang_item("macros.fragments") == Some(id)
                {
                    return expected.ty;
                }
                self.report(*stage(n, "an empty quote needs a fragment sequence type"));
                return self.error_ty();
            }
            if let Some(expected) = exp.filter(|e| self.fragment_list(e.ty, "macros.generic")) {
                let Some(name) = self.cx.reader.std().lang_item("macros.name") else {
                    return self.error_ty();
                };
                let empty = self.tys.mk_list(&[]);
                let ty = self.mk(Kind::Adt(name, empty));
                for entry in n.children().filter(|v| !v.is_token()) {
                    let Some((label, bounds)) = crate::templates::parameter_fragment(entry) else {
                        self.report(*stage(
                            entry,
                            "expected a parameter name splice with optional trait bounds",
                        ));
                        return self.error_ty();
                    };
                    if bounds.is_empty() {
                        let actual = self.check(label, None);
                        if self.fragment_list(actual, "macros.generic") {
                            continue;
                        }
                        self.expect(label, actual, Some(&Exp { ty, why: None }));
                    } else {
                        self.check(label, Some(&Exp { ty, why: None }));
                    }
                    for bound in bounds {
                        if !matches!(self.cx.reader.def(self.file,bound.index()), Some(Def::Item(id)) if self.cx.sigs.traits.get(&id).is_some_and(|tr|tr.generics.is_empty()))
                        {
                            self.report(*stage(bound, "expected a trait without arguments"));
                        }
                    }
                }
                return expected.ty;
            }
            if let Some(expected) = exp
                && let Some(singleton) = (if self.fragment_list(expected.ty, "macros.fn") {
                    Some("macros.record")
                } else if self.fragment_list(expected.ty, "macros.field") {
                    Some("macros.field")
                } else if self.fragment_list(expected.ty, "macros.variant") {
                    Some("macros.variant")
                } else {
                    None
                })
                && let Some(values) = crate::templates::entry_splices(n)
            {
                for value in values {
                    self.splice_entry(value, singleton, expected);
                }
                return expected.ty;
            }
            if let Some(expected) = exp.filter(|e| self.fragment_list(e.ty, "macros.arm")) {
                if let Some(lists) = crate::templates::entry_splices(n) {
                    for list in lists {
                        self.check(list, Some(expected));
                    }
                    return expected.ty;
                }
                if n.child(K::MatchArm).is_some() {
                    let previous = self.field_quote.replace(n.span());
                    self.match_expr(n, None, false);
                    self.field_quote = previous;
                    self.end_opened(n.span(), expected.ty, n.span());
                    return expected.ty;
                }
            }
            if let Some(expected) = exp.filter(|e| self.element_list(e.ty)) {
                // Preserve each entry's type independently. The consumer
                // of an Elems value can require a homogeneous list.
                let previous = self.field_quote.replace(n.span());
                for value in exprs(n) {
                    let outer = self.stored_element.replace(value.index());
                    self.check(value, None);
                    self.stored_element = outer;
                }
                self.field_quote = previous;
                self.end_opened(n.span(), expected.ty, n.span());
                return expected.ty;
            }
            if let Some(members) = self.cx.sigs.member_quote(self.file, n.index()) {
                let std = self.cx.reader.std();
                if let Some(expected) = exp
                    && let Kind::Adt(id, _) = self.kind(self.shallow(expected.ty))
                    && let [member] = members
                    && match &member.declaration {
                        crate::items::members::Declaration::Record(_) => {
                            std.lang_item(if n.child(K::EnumItem).is_some() {
                                "macros.generated_enum"
                            } else {
                                "macros.record"
                            }) == Some(id)
                        }
                        crate::items::members::Declaration::Forwarded { .. } => {
                            std.lang_item("macros.fn") == Some(id)
                        }
                        crate::items::members::Declaration::Function(f) => {
                            f.receiver.is_none() && std.lang_item("macros.fn") == Some(id)
                        }
                        _ => false,
                    }
                {
                    self.member_operands(n, members, None);
                    return expected.ty;
                }
                let fields = n.child(K::Field).is_some() || n.child(K::Variant).is_some();
                let tag = if n.child(K::Variant).is_some() {
                    "macros.variant"
                } else if fields {
                    "macros.field"
                } else {
                    "macros.fn"
                };
                if fields
                    && members.len() == 1
                    && let Some(expected) = exp
                    && let Kind::Adt(id, _) = self.kind(self.shallow(expected.ty))
                    && std.lang_item(tag) == Some(id)
                {
                    self.member_operands(n, members, None);
                    return expected.ty;
                }
                let (Some(sequence), Some(tag)) =
                    (std.lang_item("macros.fragments"), std.lang_item(tag))
                else {
                    self.report(*stage(n, "expected the item sequence type"));
                    return self.error_ty();
                };
                let empty = self.tys.mk_list(&[]);
                let tag = self.mk(Kind::Adt(tag, empty));
                let args = self.tys.mk_list(&[tag]);
                let ty = self.mk(Kind::Adt(sequence, args));
                self.expect(n, ty, exp);
                self.member_operands(n, members, Some(&Exp { ty, why: None }));
                return ty;
            }
            if n.child(K::FieldInit).is_some() {
                return self.initializers(n, exp);
            }
            let Some(code) = first_expr(n) else {
                return self.error_ty();
            };
            if code.kind() == K::Block && code.child(K::LBrace).is_none() {
                // The parser made a statement list from the written
                // category. Its source type is a distinct language item.
                let Some(id) = self.cx.reader.std().lang_item("macros.fragments") else {
                    self.report(*stage(n, "expected `std::macros::Stmts`"));
                    return self.error_ty();
                };
                let unit = self.unit();
                let args = self.tys.mk_list(&[unit]);
                let ty = self.mk(Kind::Adt(id, args));
                self.expect(n, ty, exp);
                self.check_quote_body(
                    n,
                    code,
                    Some(&Exp {
                        ty: unit,
                        why: None,
                    }),
                );
                return ty;
            }
            let inner = exp.and_then(|e| {
                Some(Exp {
                    ty: self.code_index(e.ty).filter(|t| !self.erased_index(*t))?,
                    why: e.why.clone(),
                })
            });
            let ty = self.check_quote_body(n, code, inner.as_ref());
            let expr = self.cx.reader.std().lang_item("macros.expr").unwrap();
            let args = self.tys.mk_list(&[ty]);
            return self.mk(Kind::Adt(expr, args));
        }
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

    /// Ordinary placed functions have concrete parameters. Only the
    /// declaration template still has a complete signature splice.
    pub(super) fn forwards_signature(&self) -> bool {
        !self.computing_code
            && self
                .cx
                .reader
                .node(self.f.file, self.f.node)
                .child(K::Params)
                .is_some_and(|ps| ps.child(K::Splice).is_some())
    }

    pub(super) fn forwarded_name(&self, n: Node<'r>) -> bool {
        n.kind() == K::Splice && n.child(K::FieldExpr).is_some() && self.forwards_signature()
    }

    /// Resolution has already validated the predicate and every splice
    /// in this template. The length can appear inline or through a let
    /// outside this function. A local in the output is a runtime value.
    fn parameter_length(&self, code: Node<'r>) -> bool {
        match code.kind() {
            K::MethodCall => code
                .child(K::Ident)
                .is_some_and(|n| n.text(self.text) == "len"),
            K::PathExpr => last_segment(code).is_some_and(|name| {
                matches!(self.cx.reader.def(self.file, name.index()), Some(Def::Local(l))
                    if l.kind == proverb_resolve::LocalKind::Let && l.decl < self.f.node)
            }),
            _ => false,
        }
    }

    /// A witness opens its hidden index only inside the current
    /// expression or statement list. Check escape before wrapping the
    /// result in Expr, including when its type is inferred.
    fn check_quote_body(
        &mut self,
        quote: Node<'r>,
        code: Node<'r>,
        expected: Option<&Exp<'r>>,
    ) -> Ty {
        let previous = self.field_quote.replace(quote.span());
        let ty = self.check(code, expected);
        self.field_quote = previous;
        self.end_opened(quote.span(), ty, code.span());
        ty
    }

    /// The binder belongs to the field handle, independent of the
    /// receiver. Only occurrences in the same quote share its type.
    pub(super) fn field_selector(&mut self, site: Node<'r>, base: Ty) -> Ty {
        let Some(code) = first_expr(site) else {
            return self.error_ty();
        };
        let ty = self.check(code, None);
        let ty = self.shallow(ty);
        let quote = std::iter::successors(site.parent(), |n| n.parent())
            .find(|n| n.kind() == K::TemplateExpr);
        let Some(quote) = quote.filter(|q| Some(q.span()) == self.field_quote) else {
            self.report(*stage(
                site,
                "expected an expression or statement template for this field selector",
            ));
            return self.error_ty();
        };
        // A name can introduce a member but cannot select one. The
        // identity of the declaring subject travels only with a field.
        if self.computing_name(ty) || matches!(self.kind(ty), Kind::Str) {
            self.report(*stage(
                site,
                "text introduces a name and does not look one up",
            ));
            return self.error_ty();
        }
        let Some(local) = crate::items::members::local(&self.cx.reader, self.file, code) else {
            self.report(*stage(site, "bind the field witness before selecting it"));
            return self.error_ty();
        };
        let (subject, any, binders) = if let Some(opening) =
            crate::items::members::field_scope(self.cx.reader.std(), &self.tys.view(), ty)
        {
            opening
        } else if matches!(self.kind(ty),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.field"))
            && let Some(param) = self.sig.params.first()
            && let Kind::Adt(id, args) = self.kind(param.ty)
            && self.cx.reader.is_lang(id, "macros.struct")
            && let [subject] = self.tys.view().list(args)
        {
            // Bare descriptors expose an opaque, possibly linear field.
            // The destination will still check the actual field ordinal.
            let subject = *subject;
            let (any, binders) = self.opaque_index();
            (subject, any, binders)
        } else {
            self.report(*stage(site, "expected a checked field witness"));
            return self.error_ty();
        };
        let base = self.shallow(base);
        let snapshot = matches!(self.kind(base), Kind::Std(crate::Std::Snap, args)
            if self.tys.list(args) == [subject]);
        if base != subject && !snapshot {
            self.report(*stage(site, "field witness belongs to another subject"));
            return self.error_ty();
        }
        let field = self.open_witness(local, quote.span(), any, binders, code, "field");
        if snapshot { self.snap(field) } else { field }
    }

    /// An unindexed quotation hides its subject. Open it for a checked
    /// helper parameter, never by unifying the two descriptor categories.
    pub(super) fn record_argument(&mut self, a: Node<'r>, expected: Ty, discard: bool) -> bool {
        let Kind::Adt(id, _) = self.kind(self.shallow(expected)) else {
            return false;
        };
        let Some(local) = crate::items::members::local(&self.cx.reader, self.file, a) else {
            return false;
        };
        let Some(actual) = self.locals.get(&local).map(|l| l.ty) else {
            return false;
        };
        if !matches!(self.kind(self.shallow(actual)),Kind::Adt(item,_) if self.cx.reader.is_lang(item,"macros.record"))
        {
            return false;
        }
        let mut scope = a;
        while scope.kind() != K::Block {
            let Some(parent) = scope.parent() else {
                return false;
            };
            scope = parent;
        }
        self.check(a, None);
        // The view constructor checks this class before entering the
        // helper. A ?Discard helper accepts a linear record as well.
        let (any, binders) = self.hidden_index(if discard { 0 } else { super::HIDDEN_LINEAR });
        let subject = self.open_witness(a.index(), scope.span(), any, binders, a, "record");
        let args = self.tys.mk_list(&[subject]);
        let view = self.mk(Kind::Adt(id, args));
        self.expect(
            a,
            view,
            Some(&Exp {
                ty: expected,
                why: None,
            }),
        );
        true
    }

    fn opaque_index(&mut self) -> (Ty, crate::ty::List) {
        self.hidden_index(super::HIDDEN_LINEAR)
    }

    fn hidden_index(&mut self, flags: u8) -> (Ty, crate::ty::List) {
        let entries = self.tys.mk_list(&[]);
        let hidden = self.mk(Kind::Hidden(entries, flags));
        let binders = self.tys.mk_list(&[hidden]);
        let value = self.mk(Kind::BoundVar(0, 0));
        (self.mk(Kind::Any(binders, value)), binders)
    }

    fn open_witness(
        &mut self,
        local: u32,
        scope: proverb_syntax::Span,
        any: Ty,
        binders: crate::ty::List,
        code: Node<'r>,
        what: &str,
    ) -> Ty {
        if let Some(o) = self
            .opened
            .iter()
            .find(|o| o.pattern == local && o.scope == scope)
        {
            return self.mk(Kind::Param(o.index));
        }
        let index = self.f.generics.len();
        let parameter =
            self.open_hidden(self.cx.reader.node(self.file, local), any, binders, scope)[0];
        self.f.to_mut().generics[index].name = format!("{what} type of {}", code.text(self.text));
        parameter
    }

    pub(super) fn splice(
        &mut self,
        n: Node<'r>,
        exp: Option<&Exp<'r>>,
        constructor_argument: bool,
    ) -> Ty {
        if self.forwarded_name(n) {
            // The definition pass accepts only the name of the input
            // here. At placement it is an ordinary string literal.
            let ty = self.mk(Kind::Str);
            self.expect(n, ty, exp);
            return ty;
        }
        let Some(code) = first_expr(n) else {
            return self.error_ty();
        };
        if self.cx.module_template
            && code.kind() == K::ForExpr
            && code.child(K::Dollar).is_some()
            && self.forwards_signature()
        {
            // The resolver validates the parameter loop and restricts
            // each arm to closed calls. Check those calls here, including
            // shadowed arms and generators with no invocations.
            for arm in code.subtree().filter(|n| n.kind() == K::MatchArm) {
                let Some(body) = arm.child(K::TemplateExpr).and_then(|t| t.child(K::Block)) else {
                    return self.error_ty();
                };
                self.check(body, None);
            }
            let ty = self.unit();
            self.expect(n, ty, exp);
            return ty;
        }
        if self.cx.module_template && self.parameter_length(code) {
            let ty = self.mk(Kind::Int(crate::IntTy::Usize));
            self.expect(n, ty, exp);
            return ty;
        }
        // In a statement list an unpunctuated splice can either be
        // the tail expression of a braced block or a sequence which
        // provides the separators itself. Resolve this after typing.
        let statement = n.parent().filter(|s| s.kind() == K::ExprStmt);
        let sequence = !is_fill(code)
            && statement.is_some_and(|s| {
                s.child(K::Semi).is_none()
                    && s.parent().is_some_and(|b| {
                        b.kind() == K::Block
                            && (b.end_index() != s.end_index() + 1 || b.child(K::LBrace).is_none())
                    })
            });
        if self.computing_code {
            let handle = exp.filter(|_| is_fill(code)).map(|expected| {
                let expr = self.cx.reader.std().lang_item("macros.expr").unwrap();
                let args = self.tys.mk_list(&[expected.ty]);
                Exp {
                    ty: self.mk(Kind::Adt(expr, args)),
                    why: expected.why.clone(),
                }
            });
            // The operand produces a handle or a literal. Only its
            // placed type must fit the enclosing expression. Check
            // that even when this branch is never selected.
            let before = self.diags.len();
            let ty = self.check(code, handle.as_ref());
            if constructor_argument && self.element_list(ty) {
                if !self.keeps(code) {
                    self.exprs.push((code.index(), ty));
                }
                return self.unit();
            }
            if matches!(self.kind(self.shallow(ty)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.variant"))
                && n.parent().is_some_and(|p| {
                    p.kind() == K::CallExpr && first_expr(p).is_some_and(|f| f.index() == n.index())
                })
            {
                if !self.keeps(code) {
                    self.exprs.push((code.index(), ty));
                }
                return ty;
            }
            if matches!(self.tys.kind(self.shallow(ty)),Kind::Adt(id,_) if self.cx.reader.is_lang(id,"macros.payload"))
            {
                // A hidden payload cannot select its own runtime type. A
                // typed hole supplies it and placement checks exact identity.
                if let Some(expected) = exp
                    && !sequence
                    && !n
                        .parent()
                        .is_some_and(|p| matches!(p.kind(), K::IdentPat | K::Param | K::MacroPat))
                {
                    if !self.keeps(code) {
                        self.exprs.push((code.index(), ty));
                    }
                    return expected.ty;
                }
                self.report(*stage(
                    code,
                    "a variant payload needs an expected expression type",
                ));
                return self.error_ty();
            }
            if let Kind::Adt(id, args) = self.tys.kind(self.shallow(ty))
                && self.cx.reader.std().lang_item("macros.var") == Some(id)
            {
                let Some(index) = self.tys.list(args).first().copied() else {
                    return self.error_ty();
                };
                // Even a diagnostics-only pass needs the handle type to
                // classify a borrowed or assigned place after this check.
                if !self.keeps(code) {
                    self.exprs.push((code.index(), ty));
                }
                if !sequence && self.erased_index(index) {
                    // The initializer determines a binding's type. A proof's
                    // proposition still comes from the instantiated callee.
                    if let Some(expected) = exp
                        && (self.tys.kind(self.shallow(expected.ty)) == Kind::Proof
                            || n.parent().is_some_and(|p| p.kind() == K::IdentPat))
                    {
                        return expected.ty;
                    }
                    // Each stored entry has an independent type. Keep it
                    // opaque until this handle has an active declaration.
                    if self.stored_element == Some(n.index())
                        && let Some(scope) = self.field_quote
                        && let Some(local) =
                            crate::items::members::local(&self.cx.reader, self.file, code)
                    {
                        let (any, binders) = self.opaque_index();
                        return self.open_witness(local, scope, any, binders, code, "variable");
                    }
                }
                if sequence || self.erased_index(index) {
                    self.report(*stage(n, "expected a binding or read with a known type"));
                    return self.error_ty();
                }
                if self.diags.len() == before {
                    self.expect(n, index, exp);
                }
                return index;
            }
            if n.parent()
                .is_some_and(|p| matches!(p.kind(), K::IdentPat | K::Param | K::MacroPat))
            {
                if self.diags.len() == before {
                    self.report(*stage(code, "a binding needs a variable of type `Var<T>`"));
                }
                return self.error_ty();
            }
            if let Kind::Adt(id, args) = self.tys.kind(self.shallow(ty))
                && self.cx.reader.std().lang_item("macros.fragments") == Some(id)
            {
                if self.element_list(ty)
                    && n.parent().is_some_and(|p| p.kind() == K::ArrayExpr)
                    && let Some(element) = exp
                {
                    if !self.keeps(code) {
                        self.exprs.push((code.index(), ty));
                    }
                    return element.ty;
                }
                if self.element_list(ty)
                    && n.parent().is_some_and(|p| p.kind() == K::ParenExpr)
                    && let Some(scope) = self.field_quote
                {
                    // A heterogeneous tuple's arity and element types are
                    // private until the sequence is placed. Never let the
                    // host Fragments type escape into the generated code.
                    if !self.keeps(code) {
                        self.exprs.push((code.index(), ty));
                    }
                    let (any, binders) = self.opaque_index();
                    let tuple = self.open_witness(n.index(), scope, any, binders, code, "tuple");
                    self.expect(n, tuple, exp);
                    return tuple;
                }
                // Only Stmts is Fragments<()>. Check the index before
                // lowering any sequence to an opaque evaluator handle.
                let unit = self.unit();
                if statement.is_some()
                    && let [element] = self.tys.list(args)
                    && let Kind::Adt(entry, _) = self.kind(*element)
                {
                    let name = &self.cx.reader.item(entry).name;
                    if self.cx.reader.fragment_entry(entry, name) {
                        let category = if name == "Fn" {
                            "Items".to_owned()
                        } else {
                            format!("{name}s")
                        };
                        self.report(*stage(
                            n,
                            &format!("{category} cannot be placed where statements are expected"),
                        ));
                        return self.error_ty();
                    }
                }
                if statement.is_none()
                    || !matches!(self.tys.list(args), [t] if self.shallow(*t) == unit)
                {
                    self.report(*stage(n, "place `Stmts` directly in a statement list"));
                    return self.error_ty();
                }
                self.expect(n, unit, exp);
                return unit;
            }
            if sequence && self.diags.len() == before {
                self.report(*stage(n, "an expression statement needs a semicolon here"));
                return self.error_ty();
            }
            if let Some((any, binders, snapshot)) = crate::items::members::expression_scope(
                self.cx.reader.std(),
                &self.tys.view(),
                self.shallow(ty),
            ) {
                let Some(local) = crate::items::members::local(&self.cx.reader, self.file, code)
                else {
                    self.report(*stage(n, "bind the expression witness before splicing it"));
                    return self.error_ty();
                };
                let Some(scope) = self.field_quote else {
                    self.report(*stage(n, "expected an expression or statement template"));
                    return self.error_ty();
                };
                let carrier = self.open_witness(local, scope, any, binders, code, "expression");
                let index = if snapshot {
                    self.snap(carrier)
                } else {
                    carrier
                };
                if self.diags.len() == before {
                    self.expect(n, index, exp);
                }
                return index;
            }
            if let Some(ty) = self.code_index(ty) {
                if self.erased_index(ty) {
                    if let Some(expected) = exp
                        && (self.asks_for_evidence(expected.ty)
                            || self.tys.kind(self.shallow(expected.ty)) == Kind::Proof)
                    {
                        let proof = self.mk(Kind::Proof);
                        self.expect(n, proof, exp);
                        return proof;
                    }
                    self.report(*stage(code, "a splice needs a known expression type here"));
                    return self.error_ty();
                }
                if self.diags.len() == before {
                    self.expect(n, ty, exp);
                }
                return ty;
            }
            if self.computing_name(ty) {
                // The enclosing borrow or assignment needs the operand
                // category even in the diagnostics-only pass.
                if !self.keeps(code) {
                    self.exprs.push((code.index(), ty));
                }
                let text = self.mk(Kind::Str);
                if self.diags.len() == before {
                    self.expect(n, text, exp);
                }
                return text;
            }
            let value = self.zonk(ty);
            if self.opaque_type(value) {
                self.report(*stage(
                    code,
                    "a Type cannot be placed where an expression is expected",
                ));
                return self.error_ty();
            }
            if crate::literal(&mut self.tys, self.cx.sigs, value) == Some(true) {
                if self.diags.len() == before {
                    // A literal crosses the boundary unchanged. Name the
                    // producing expression in a mismatch or conversion.
                    self.expect(code, ty, exp);
                }
                return ty;
            }
            if !matches!(self.tys.kind(self.shallow(ty)), Kind::Error) {
                self.report(*stage(code, "expected expression code or a Literal value"));
            }
            return self.error_ty();
        }
        if sequence {
            self.report(*stage(n, "an expression statement needs a semicolon here"));
            return self.error_ty();
        }
        if code.kind() == K::PathExpr
            && let Some(name) = last_segment(code)
        {
            match self.cx.reader.def(self.file, name.index()) {
                Some(Def::Local(l))
                    if self.f.params.iter().any(|p| p.decl == l.decl)
                        || self.f.receiver.is_some_and(|(_, token)| token == l.decl) =>
                {
                    return self.check(code, exp);
                }
                Some(Def::Local(binding)) if binding.kind == proverb_resolve::LocalKind::Let => {
                    let text = name.text(self.text);
                    self.report(Diagnostic::new(
                        codes::MACRO_STAGE,
                        format!("write `{text}` to use the template local"),
                        n.span(),
                        "a splice reads a value from outside the template",
                    ));
                    return self.error_ty();
                }
                Some(def) if checked_constant(self.cx, def, false) => return self.check(code, exp),
                Some(Def::Unresolved) | None => return self.error_ty(),
                _ => {}
            }
        }
        self.report(
            Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                "a fixed splice needs a macro parameter or scalar constant",
                code.span(),
                "this splice computes code",
            )
            .help("splice a parameter directly with `$name`"),
        );
        self.error_ty()
    }

    fn constant_argument(&mut self, arg: Node<'r>, ty: Ty) {
        let aggregate = crate::templates::unit_enum(self.cx.sigs, ty).is_some()
            || crate::templates::fixed_array(self.cx.sigs, ty).is_some()
            || crate::templates::nested_record(self.cx.sigs, ty).is_some();
        if !crate::constants::macro_constant_source(
            &self.cx.reader,
            self.cx.sigs,
            self.file,
            arg,
            aggregate,
        ) {
            if let Some(reason) = crate::constants::argument_restriction(
                &self.cx.reader,
                self.cx.sigs,
                self.file,
                arg,
            ) {
                self.report(*stage(arg, &format!("an argument of a macro {reason}")));
            } else {
                self.report(*stage(
                    arg,
                    "this macro argument must be a constant expression",
                ));
            }
        } else if arg.kind() != K::Lit
            && let Err(crate::constants::NoValue::Stops(file, diagnostic)) =
                crate::constants::macro_scalar(&self.cx.reader, self.cx.sigs, self.file, arg, ty)
            && file == self.file
        {
            self.report(*diagnostic);
        }
    }

    fn named_options(
        &mut self,
        call: Node<'r>,
        record: Option<proverb_resolve::ItemId>,
        scalars: &[crate::items::ParamSig],
        derive_name: Option<&str>,
    ) -> Vec<Option<(Node<'r>, Ty)>> {
        let sigs = self.cx.sigs;
        let adt = record.and_then(|id| sigs.adts.get(&id));
        let option = self.cx.reader.std().lang_item("option");
        let count = adt.map_or(scalars.len(), |a| a.fields.len());
        let slot = |i: usize| match adt {
            Some(a) => (a.fields[i].name.as_str(), a.fields[i].ty),
            None => (scalars[i].name.as_str(), scalars[i].ty),
        };
        let mut seen = vec![None; count];
        let mut named = false;
        let derive = derive_name.is_some();
        let args = if derive {
            call.child(K::DeriveArgs)
        } else {
            Some(call)
        };
        for part in args
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|n| !n.is_token())
            .skip(usize::from(!derive))
        {
            if let Some(name) = derive_name
                && part.child(K::Eq).is_none()
            {
                let message = if part.child(K::StructExpr).is_some() {
                    format!("the options of {name} are given by name")
                } else {
                    "arguments of a macro in a derive list are written key = value".to_owned()
                };
                self.report(*stage(part, &message));
                // The positional argument may be intended for any required key.
                return seen;
            }
            if !derive && part.kind() != K::MacroOption {
                if named {
                    self.report(*stage(
                        part,
                        "positional arguments must come before named options",
                    ));
                }
                continue;
            }
            named = true;
            let (Some(key), Some(value)) = (part.child(K::Ident), first_expr(part)) else {
                continue;
            };
            let name = key.text(self.text);
            let Some(index) = (0..count).find(|&i| slot(i).0 == name) else {
                let reason = match adt {
                    Some(a) => format!("{} has no field {name}", a.name),
                    None => format!("no scalar parameter named {name}"),
                };
                self.report(*stage(key, &reason));
                continue;
            };
            if seen[index].is_some() {
                self.report(*stage(key, "this macro option is given twice"));
                continue;
            }
            let (_, declared) = slot(index);
            let ty = crate::templates::option_payload(sigs, option, declared).unwrap_or(declared);
            seen[index] = Some((value, ty));
            let why = if let Some(adt) = adt {
                if !self.field_visible(adt, index) {
                    self.field_not_visible(key, adt, index);
                    continue;
                }
                let field = &adt.fields[index];
                Some(super::Why {
                    file: adt.file,
                    span: field.span,
                    reason: super::Reason::Field(&field.name),
                })
            } else {
                None
            };
            let exp = Exp { ty, why };
            self.check(value, Some(&exp));
            self.constant_argument(value, ty);
        }
        for (index, given) in seen.iter().enumerate() {
            let (name, ty) = slot(index);
            if given.is_none() && crate::templates::option_payload(sigs, option, ty).is_none() {
                self.report(Diagnostic::new(
                    codes::MACRO_STAGE,
                    format!("option {name} is not given"),
                    call.span(),
                    "supply a value for this field",
                ));
            }
        }
        seen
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
                let f = &self.cx.sigs.fns[fid.0 as usize];
                if let Some(crate::templates::Code::Entry {
                    constants,
                    rest,
                    options,
                    ..
                }) = self.cx.sigs.macro_code.get(&(f.file.0, f.node))
                {
                    if let Some(id) = options {
                        self.named_options(n, Some(*id), &[], None);
                    } else if let Some(option) = n.child(K::MacroOption) {
                        self.report(Diagnostic::new(
                            codes::MACRO_UNSUPPORTED,
                            "this macro has no options parameter",
                            option.span(),
                            "unexpected named option",
                        ));
                    }
                    for (i, formal) in
                        crate::templates::constant_arguments(constants, *rest, args.len())
                    {
                        let ty = f.params[formal].ty;
                        if matches!(self.kind(ty), Kind::Str) {
                            // The string is only a transport for Name. Reject
                            // an invalid argument before ordinary call checking
                            // can also diagnose the erased parameter type.
                            if !args[i]
                                .child(K::Str)
                                .is_some_and(|s| super::text_literal(s.text(self.text)))
                            {
                                self.report(*stage(
                                    args[i],
                                    "a name argument needs a string literal",
                                ));
                                return self.error_ty();
                            }
                        } else {
                            self.constant_argument(args[i], ty);
                        }
                    }
                }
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

    pub(super) fn macro_value(&mut self, name: Node<'r>) -> Ty {
        self.report(Diagnostic::new(
            codes::MACRO_USE,
            format!(
                "`{}` is a macro and cannot be used as a value",
                name.text(self.text)
            ),
            name.span(),
            "a macro has no function address",
        ));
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

/// Derive arguments have no enclosing runtime function. Type check
/// them in the declaring item's scope before constructing the guest record.
pub(crate) fn derive_options(
    cx: &Cx<'_>,
    req: &crate::items::members::Request,
    record: Option<proverb_resolve::ItemId>,
    signature: &FnSig,
    diagnostics: &mut Vec<(proverb_resolve::FileId, Diagnostic)>,
) -> Option<Vec<Option<crate::typed_out::macro_code::RecordValue>>> {
    let bound = cx.reader.node(req.file, req.bound);
    let mut scope = super::item_scope(cx.reader.item(req.subject), signature.params.last()?.ty);
    scope.file = req.file;
    scope.node = req.bound;
    let mut fcx = Fcx::new(cx, &scope);
    let slots = fcx.named_options(
        bound,
        record,
        &signature.params[1..],
        Some(&cx.reader.item(req.entry).name),
    );
    let result = fcx.finish();
    let failed = result.diags.iter().any(|(_, d)| !d.is_warning());
    diagnostics.extend(result.diags);
    if failed {
        return None;
    }
    slots
        .into_iter()
        .map(|slot| {
            let Some((value, ty)) = slot else {
                return Some(None);
            };
            let Some(scalar) =
                crate::constants::macro_scalar(&cx.reader, cx.sigs, req.file, value, ty)
                    .ok()
                    .and_then(|v| {
                        crate::templates::record_value(
                            cx.sigs,
                            cx.reader.std().lang_item("option"),
                            ty,
                            &v,
                        )
                    })
            else {
                diagnostics.push((req.file, *stage(value, "expected a constant option")));
                return None;
            };
            Some(Some(scalar))
        })
        .collect()
}
