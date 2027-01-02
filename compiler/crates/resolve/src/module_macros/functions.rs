//! A function argument resolves at the call site. Only the header is
//! borrowed for generation. The generated call records the original
//! declaration, even when an import or a parameter has the same spelling.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Parameter {
    pub name: Option<u32>,
    pub function: u32,
    // At most one parameter of each kind. Preserve the author's order.
    pub flag: Option<u32>,
    order: [Option<Slot>; 3],
}

#[derive(Clone, Copy)]
enum Slot {
    Name,
    Function,
    Flag,
}

pub(super) struct Argument<'a> {
    pub name: String,
    pub target: &'a Target<'a>,
    pub flag: Option<bool>,
}

fn scalar(w: &World, uses: &Uses, p: Node<'_>, tag: &str) -> Option<u32> {
    let ty = one(p)?;
    if p.kind() != K::Param
        || p.child(K::Mut).is_some()
        || p.child(K::Amp).is_some()
        || ty.kind() != K::PathType
        || ty.child(K::ValueArgs).is_some()
        || segment(ty)?.child(K::GenericArgs).is_some()
        || !w.is_lang(item(uses, ty)?, tag)
    {
        return None;
    }
    Some(p.child(K::Ident)?.index())
}

/// On a failed definition, explain the operation on the resolved Fn
/// parameter. A different binding with the same spelling is unrelated.
pub(super) fn definition_error(
    w: &World,
    uses: &Uses,
    text: &str,
    decl: Node<'_>,
    evaluated: bool,
) -> Option<Diagnostic> {
    let params = decl.child(K::Params)?;
    for p in params.children().filter(|p| p.kind() == K::Param) {
        if let Some(reference) = p.child(K::RefType)
            && reference.child(K::Mut).is_some()
            && let Some(id) = one(reference).and_then(|ty| item(uses, ty))
            && w.is_lang(id, "macros.fn")
        {
            return Some(invalid(p.span(), "function declarations are read-only"));
        }
    }
    let parameter = Parameter::read(w, uses, params)?;
    let block = decl.child(K::Block)?;
    for expr in block.subtree() {
        if !evaluated
            && expr.kind() == K::CallExpr
            && let Some(super::fallible::Outcome::Success(value)) =
                super::fallible::constructor(w, uses, expr)
            && value.kind() == K::TemplateExpr
        {
            return Some(invalid(
                value.span(),
                "name the template with a typed `let` before returning it",
            ));
        }
        if parameter.field(uses, text, expr, "body") {
            return Some(
                Diagnostic::new(
                    codes::UNRESOLVED,
                    "a function generator cannot inspect the implementation",
                    expr.span(),
                    "no body on a function declaration",
                )
                .help("use the declaration's signature or call the function"),
            );
        }
        if expr.kind() == K::AssignExpr {
            let lhs = expr.children().find(|n| !n.is_token())?;
            let mut root = lhs;
            while root.kind() == K::FieldExpr {
                root = root.children().find(|n| !n.is_token())?;
            }
            if parameter.owns(uses, root) {
                return Some(
                    Diagnostic::new(
                        codes::UNRESOLVED,
                        "cannot change the input function",
                        lhs.span(),
                        "function declarations are read-only",
                    )
                    .help("choose the new name in the generated declaration"),
                );
            }
        }
    }
    if let Some(last) = block.children().filter(|n| !n.is_token()).last()
        && last.kind() == K::ExprStmt
        && last.child(K::Semi).is_none()
        && let Some(value) = one(last)
        && parameter.owns(uses, value)
    {
        return Some(
            Diagnostic::new(
                codes::UNRESOLVED,
                "cannot return the input function",
                value.span(),
                "expected a newly generated declaration",
            )
            .help("give the new function its own name and call the input from its body"),
        );
    }
    for output in decl.declarations().filter(|n| n.kind() == K::FnItem) {
        let matching = output
            .child(K::Params)
            .and_then(one)
            .and_then(one)
            .is_some_and(|n| parameter.field(uses, text, n, "signature"));
        for field in output.subtree().filter(|n| n.kind() == K::FieldExpr) {
            if !matching && parameter.field(uses, text, field, "arguments") {
                return Some(invalid(
                    field.span(),
                    "arguments used outside the matching signature",
                ));
            }
        }
    }
    None
}

impl Parameter {
    pub(super) fn read(w: &World, uses: &Uses, params: Node<'_>) -> Option<Self> {
        let mut name = None;
        let mut function = None;
        let mut flag = None;
        let mut order = [None; 3];
        for (i, p) in params.children().filter(|c| !c.is_token()).enumerate() {
            let slot = order.get_mut(i)?;
            *slot = Some(if let Some(id) = scalar(w, uses, p, "macros.fn") {
                if function.replace(id).is_some() {
                    return None;
                }
                Slot::Function
            } else if let Some(id) = scalar(w, uses, p, "macros.name") {
                if name.replace(id).is_some() {
                    return None;
                }
                Slot::Name
            } else {
                let ty = one(p)?;
                if p.kind() != K::Param
                    || p.child(K::Mut).is_some()
                    || p.child(K::Amp).is_some()
                    || !primitive(uses, ty)
                    || !matches!(binding(uses,ty), Some(Def::Builtin(i)) if crate::names::BUILTIN[i as usize].0 == "bool")
                    || flag.replace(p.child(K::Ident)?.index()).is_some()
                {
                    return None;
                }
                Slot::Flag
            });
        }
        Some(Self {
            name,
            function: function?,
            flag,
            order,
        })
    }

    pub(super) fn position(self, binder: u32) -> Option<usize> {
        self.order.iter().position(|slot| match slot {
            Some(Slot::Function) => self.function == binder,
            Some(Slot::Name) => self.name == Some(binder),
            Some(Slot::Flag) => self.flag == Some(binder),
            None => false,
        })
    }

    fn owns(self, uses: &Uses, expr: Node<'_>) -> bool {
        expr.kind() == K::PathExpr
            && expr.only_child().is_some_and(|s| s.only_child().is_some())
            && matches!(binding(uses,expr), Some(Def::Local(l)) if l.kind==LocalKind::Param && l.decl==self.function)
    }

    pub(super) fn field(self, uses: &Uses, text: &str, expr: Node<'_>, name: &str) -> bool {
        expr.kind() == K::FieldExpr
            && expr.child(K::Ident).is_some_and(|x| x.text(text) == name)
            && expr.child(K::PathExpr).is_some_and(|p| self.owns(uses, p))
    }

    pub(super) fn forwards(self, uses: &Uses, text: &str, call: Node<'_>) -> Option<()> {
        if call.kind() != K::CallExpr || !self.owns(uses, one(call.child(K::Splice)?)?) {
            return None;
        }
        let args = one(call.child(K::Args)?)?;
        (args.kind() == K::Splice && self.field(uses, text, one(args)?, "arguments")).then_some(())
    }

    pub(super) fn argument<'w, 'a>(
        self,
        w: &'w World,
        file: FileId,
        uses: &Uses,
        site: Node<'_>,
        inputs: &'a mut Inputs<'w>,
        claimed: &Claims,
    ) -> Result<Argument<'a>, Box<Diagnostic>> {
        inputs.work.requests += 1;
        let arity = || invalid(site.span(), "wrong arguments for this declaration");
        let call = site.child(K::BangExpr).ok_or_else(arity)?;
        let mut args = call.children().filter(|n| !n.is_token()).skip(1);
        let (mut function, mut n, mut flag) = (None, None, None);
        for slot in self.order.into_iter().flatten() {
            let arg = args.next().ok_or_else(arity)?;
            match slot {
                Slot::Name => n = Some(arg),
                Slot::Function => function = Some(arg),
                Slot::Flag => {
                    flag = Some(
                        super::fallible::boolean(arg)
                            .ok_or_else(|| invalid(arg.span(), "expected a boolean constant"))?,
                    );
                }
            }
        }
        if args.next().is_some() {
            return Err(arity().into());
        }
        let f = function.ok_or_else(arity)?;
        if f.kind() != K::PathExpr
            || f.subtree()
                .any(|n| matches!(n.kind(), K::GenericArgs | K::ValueArgs))
        {
            return Err(invalid(f.span(), "expected a function path").into());
        }
        let name = if let Some(n) = n {
            literal(n, &w.file(file).text).ok_or_else(|| invalid(n.span(), "expected a name"))?
        } else {
            String::new()
        };
        let path = || {
            invalid(
                f.span(),
                "expected a function path to a visible declaration",
            )
        };
        let id = item(uses, f).ok_or_else(|| {
            let src = w.file(file);
            if f.only_child().is_some()
                && let Some(&prior) =
                    claimed.get(&(src.module, false, f.text(&src.text).to_owned()))
            {
                let d = invalid(f.span(), "this function is generated in the same package")
                    .help("pass the original function to both generators");
                return show_prior(w, file, d, prior, "generated by this invocation");
            }
            path()
        })?;
        // The header is shared. The right to see it belongs to this site.
        if !w.visible(w.item(id), file) {
            return Err(path().into());
        }
        use std::collections::hash_map::Entry;
        let target = match inputs.targets.entry(id) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let target = Target::read(w, id, &mut inputs.imports, &mut inputs.work)
                    .ok_or_else(|| {
                        invalid(
                            f.span(),
                            "expected a runtime function with a supported signature",
                        )
                    })?;
                entry.insert(target)
            }
        };
        // The same input can be used by callers with different access.
        // A copied bound must be available at the new declaration too.
        if target
            .bounds
            .iter()
            .any(|(_, def)| matches!(*def, Def::Item(id) if !w.visible(w.item(id), file)))
        {
            return Err(invalid(f.span(), "a function bound is private here").into());
        }
        Ok(Argument { name, target, flag })
    }
}

/// A filter on the passing mode is a subset of three cases. Check
/// its bindings once, then intersect repeated filters without materializing the sequence.
#[derive(Clone, Copy)]
pub(super) struct Modes([bool; 3]);

const VALUE: usize = 0;
const SHARED: usize = 1;
const EXCLUSIVE: usize = 2;

// Each selected statement is a complete call with literal arguments.
// Its callee belongs to the template's package. Keep the syntax and
// resolved identity together, even when a caller declares the same name.
#[derive(Clone, Copy)]
struct Call<'a> {
    statement: Node<'a>,
    callee: Def,
}

pub(super) struct ByMode<'a>([Option<std::rc::Rc<[Call<'a>]>>; 3]);

fn selected_mode(w: &World, def: Def) -> Option<usize> {
    let Def::Variant(id, index) = def else {
        return None;
    };
    if !w.is_lang(id, "macros.mode") {
        return None;
    }
    match w.item(id).variants.get(index as usize)?.0.as_str() {
        "Value" => Some(VALUE),
        "Ref" => Some(SHARED),
        "RefMut" => Some(EXCLUSIVE),
        _ => None,
    }
}

fn parameter_mode(ty: Node<'_>) -> usize {
    if ty.kind() != K::RefType {
        VALUE
    } else if ty.child(K::Mut).is_some() {
        EXCLUSIVE
    } else {
        SHARED
    }
}

impl<'a> ByMode<'a> {
    /// The header and all arms are validated even for a zero-argument
    /// function. Only the first matching arm contributes to each mode.
    pub(super) fn read(
        w: &World,
        uses: &Uses,
        text: &str,
        input: Parameter,
        repeat: Node<'a>,
    ) -> Option<Self> {
        let binding_name = repeat.child(K::IdentPat)?.only_child()?;
        if binding_name.kind() != K::Ident
            || !input.field(uses, text, repeat.child(K::FieldExpr)?, "params")
        {
            return None;
        }
        let stmt = one(one(repeat.child(K::TemplateExpr)?)?)?;
        if stmt.kind() != K::ExprStmt || one(stmt)?.kind() != K::Splice {
            return None;
        }
        let branch = one(one(stmt)?)?;
        if branch.kind() != K::MatchExpr || branch.child(K::Dollar).is_none() {
            return None;
        }
        let subject = branch.child(K::FieldExpr)?;
        let var = one(subject)?;
        if subject.child(K::Ident)?.text(text) != "mode"
            || var.kind() != K::PathExpr
            || var.only_child()?.only_child()?.kind() != K::Ident
            || !matches!(binding(uses, var), Some(Def::Local(l)) if l.decl == binding_name.index())
        {
            return None;
        }
        let mut table = Self(Default::default());
        for arm in branch.children().filter(|c| c.kind() == K::MatchArm) {
            let (pattern, value) = operands(arm)?;
            let select = match pattern.kind() {
                K::WildPat => None,
                K::PathPat if pattern.children().all(|c| c.is_token()) => {
                    let name = pattern.children().filter(|n| n.kind() == K::Ident).last()?;
                    Some(selected_mode(w, uses.def(name.index())?)?)
                }
                _ => return None,
            };
            if value.kind() != K::TemplateExpr || one(value)?.kind() != K::Block {
                return None;
            }
            let mut calls = Vec::new();
            for statement in one(value)?.children().filter(|n| !n.is_token()) {
                let call = one(statement)?;
                if statement.kind() != K::ExprStmt
                    || statement.child(K::Semi).is_none()
                    || call.kind() != K::CallExpr
                {
                    return None;
                }
                let (path, args) = operands(call)?;
                if path.kind() != K::PathExpr
                    || path.only_child()?.only_child()?.kind() != K::Ident
                    || path.span().start != statement.span().start
                    || args.kind() != K::Args
                    || args.children().any(|n| !n.is_token() && n.kind() != K::Lit)
                {
                    return None;
                }
                let id = item(uses, path)?;
                if w.item(id).kind != crate::ItemKind::Fn {
                    return None;
                }
                calls.push(Call {
                    statement,
                    callee: Def::Item(id),
                });
            }
            let calls: std::rc::Rc<[_]> = calls.into();
            for (mode, slot) in table.0.iter_mut().enumerate() {
                if slot.is_none() && select.is_none_or(|index| index == mode) {
                    *slot = Some(calls.clone());
                }
            }
        }
        Some(table)
    }

    pub(super) fn place(
        &self,
        target: &Target<'_>,
        text: &SourceText,
        out: &mut Assembly,
        bindings: &mut Bindings,
    ) -> Option<()> {
        // Counts alone cannot recover this order. Iterate the borrowed
        // parameter nodes, without making another copy of the signature.
        for p in target.params.children().filter(|p| p.kind() == K::Param) {
            let mode = parameter_mode(one(p)?);
            let Some(calls) = &self.0[mode] else { continue };
            for call in calls.iter() {
                let span = call.statement.span();
                bindings.definitions.push((out.end().1, call.callee));
                out.copy(text, span.start..span.end, [call.statement]);
                out.space("\n");
            }
        }
        Some(())
    }
}

impl Modes {
    fn filter(&mut self, w: &World, uses: &Uses, text: &str, closure: Node<'_>) -> Option<()> {
        if closure.kind() != K::ClosureExpr {
            return None;
        }
        let (params, test) = operands(closure)?;
        if params.kind() != K::Params || test.kind() != K::BinExpr {
            return None;
        }
        let p = one(params)?;
        let pat = p.only_child()?;
        if p.kind() != K::ClosureParam || pat.kind() != K::IdentPat {
            return None;
        }
        let binder = pat.only_child()?.index();
        let (a, b) = operands(test)?;
        let (field, value) = if a.kind() == K::FieldExpr {
            (a, b)
        } else {
            (b, a)
        };
        let receiver = one(field)?;
        if field.kind() != K::FieldExpr
            || field.child(K::Ident)?.text(text) != "mode"
            || receiver.kind() != K::PathExpr
            || receiver.only_child()?.only_child()?.kind() != K::Ident
            || !matches!(binding(uses,receiver),Some(Def::Local(l)) if l.decl==binder)
            || value.kind() != K::PathExpr
            || value
                .subtree()
                .any(|n| matches!(n.kind(), K::GenericArgs | K::ValueArgs))
        {
            return None;
        }
        let selected = selected_mode(w, binding(uses, value)?)?;
        let equal = test.child(K::EqEq).is_some();
        if !equal && test.child(K::Ne).is_none() {
            return None;
        }
        for (i, keep) in self.0.iter_mut().enumerate() {
            *keep &= (i == selected) == equal;
        }
        Some(())
    }

    pub(super) fn count(self, target: &Target<'_>) -> u32 {
        self.0
            .into_iter()
            .zip(target.counts)
            .filter_map(|(keep, n)| keep.then_some(n))
            .sum()
    }
}

impl Parameter {
    /// Only a terminal length can discard ordering. A future iterator
    /// over this list must preserve the positions and order of the inputs.
    pub(super) fn length(
        self,
        w: &World,
        uses: &Uses,
        text: &str,
        expr: Node<'_>,
    ) -> Option<Modes> {
        if expr.kind() != K::MethodCall || expr.child(K::Ident)?.text(text) != "len" {
            return None;
        }
        let (mut list, args) = operands(expr)?;
        if args.kind() != K::Args || args.children().any(|n| !n.is_token()) {
            return None;
        }
        let mut modes = Modes([true; 3]);
        while list.kind() == K::MethodCall {
            let (input, args) = operands(list)?;
            if args.kind() != K::Args {
                return None;
            }
            match list.child(K::Ident)?.text(text) {
                "rev" if args.children().all(|n| n.is_token()) => {}
                "filter" => modes.filter(w, uses, text, one(args)?)?,
                _ => return None,
            }
            list = input;
        }
        self.field(uses, text, list, "params").then_some(modes)
    }
}

/// One expansion batch borrows only the written declarations. No IDs
/// or source nodes survive re-resolution or installation of the outputs.
#[derive(Default)]
pub(super) struct Inputs<'w> {
    targets: FastMap<ItemId, Target<'w>>,
    imports: crate::resolve::SignatureImports<'w>,
    pub work: crate::package::FunctionInputWork,
}

pub(super) struct Target<'w> {
    pub(super) id: ItemId,
    pub name: &'w str,
    text: &'w SourceText,
    signature: Vec<Node<'w>>,
    type_args: Vec<&'w str>,
    // Trait paths in source order, relative to the copied signature.
    bounds: Vec<(u32, Def)>,
    params: Node<'w>,
    counts: [u32; 3],
}

impl<'w> Target<'w> {
    fn read(
        w: &'w World,
        id: ItemId,
        imports: &mut crate::resolve::SignatureImports<'w>,
        work: &mut crate::package::FunctionInputWork,
    ) -> Option<Self> {
        let input = w.item(id);
        if input.kind != crate::ItemKind::Fn {
            return None;
        }
        let src = w.file(input.file);
        let decl = src.parsed.tree.node(input.node);
        if decl.kind() != K::FnItem
            || decl.child(K::Logic).is_some()
            || decl.child(K::Extern).is_some()
            || decl.children().any(|c| {
                !c.is_token()
                    && !matches!(
                        c.kind(),
                        K::Vis | K::Generics | K::Params | K::Ret | K::Needs | K::Gives | K::Block
                    )
            })
        {
            return None;
        }
        let name = decl.child(K::Ident)?.text(&src.text);
        let params = decl.child(K::Params)?;
        let ret = decl.child(K::Ret);
        let generics = decl.child(K::Generics);
        let mut type_args = Vec::new();
        if let Some(g) = generics {
            for p in g.children().filter(|c| !c.is_token()) {
                if p.kind() != K::GenericParam
                    || p.children()
                        .any(|n| !matches!(n.kind(), K::Ident | K::Colon | K::Bounds))
                {
                    return None;
                }
                let name = p.child(K::Ident)?.text(&src.text);
                // Generated primitive names are bound at definition time.
                if crate::names::find_in(crate::names::BUILTIN, "prim", name).is_some() {
                    return None;
                }
                type_args.push(name);
            }
        }
        // Resolve paths in the source module, without entering the body.
        let signature: Vec<_> = decl
            .children()
            .filter(|c| {
                matches!(
                    c.kind(),
                    K::Generics | K::Params | K::Arrow | K::Ret | K::Needs | K::Gives
                )
            })
            .collect();
        let uses = crate::resolve::signature_bindings(w, input.file, &signature, imports, work);
        // The type parameter is rebound in the new declaration, but
        // each bound retains the trait chosen in the original module.
        let mut bounds = Vec::new();
        if let Some(g) = generics {
            for b in g.subtree().filter(|n| n.kind() == K::Bound) {
                let path = one(b)?;
                if path.kind() != K::PathType || path.only_child()?.only_child()?.kind() != K::Ident
                {
                    return None;
                }
                let def = binding(&uses, path)?;
                match def {
                    Def::Item(id) if w.item(id).kind == crate::ItemKind::Interface => {}
                    Def::Builtin(i)
                        if crate::names::BUILTIN[i as usize].2 == crate::names::Standing::Trait => {
                    }
                    _ => return None,
                }
                bounds.push((path.span().start - g.span().start, def));
            }
        }
        let supported = |t: Node<'_>| {
            primitive(&uses, t)
                || (t.kind() == K::PathType
                    && t.only_child()
                        .and_then(|s| s.only_child())
                        .is_some_and(|n| n.kind() == K::Ident)
                    && matches!(binding(&uses,t), Some(Def::Local(l))
                        if l.kind == LocalKind::Generic && l.type_namespace))
        };
        let mut counts = [0; 3];
        for p in params.children().filter(|p| !p.is_token()) {
            let ty = one(p)?;
            counts[parameter_mode(ty)] += 1;
            let value = if ty.kind() == K::RefType {
                one(ty)?
            } else {
                ty
            };
            if p.kind() != K::Param
                || p.child(K::Mut).is_some()
                || !supported(value)
                || p.child(K::Ident).is_none()
            {
                return None;
            }
        }
        if let Some(ret) = ret {
            let result = one(ret)?;
            if result.kind() == K::NamedRet {
                for p in result.children().filter(|p| !p.is_token()) {
                    if p.kind() != K::Param || p.child(K::Ident).is_none() || !supported(one(p)?) {
                        return None;
                    }
                }
            } else if !supported(result) {
                return None;
            }
        }
        for &clause in &signature {
            if matches!(clause.kind(), K::Needs | K::Gives) {
                local_proofs(&uses, decl, clause)?;
            }
        }
        Some(Self {
            id,
            name,
            text: &src.text,
            signature,
            type_args,
            bounds,
            params,
            counts,
        })
    }

    pub(super) fn local_name(&self, decl: u32) -> String {
        let mut name = format!("__macro_local_{decl}");
        while self.signature.iter().any(|part| {
            part.subtree()
                .any(|t| t.kind() == K::Ident && t.text(self.text) == name)
        }) {
            name.push('_');
        }
        name
    }

    pub(super) fn signature(&self, out: &mut Assembly, bindings: &mut Bindings) {
        let base = out.end().1;
        bindings
            .definitions
            .extend(self.bounds.iter().map(|&(at, def)| (base + at, def)));
        // Preserve the relative spans of parameters, named results and
        // conditions. No attributes, modifiers, visibility or body.
        let start = self.signature[0].span().start;
        let end = self.signature[self.signature.len() - 1].span().end;
        out.copy(self.text, start..end, self.signature.iter().copied());
    }

    pub(super) fn callee(&self, out: &mut Assembly, bindings: &mut Bindings) -> Option<()> {
        bindings.definitions.push((out.end().1, Def::Item(self.id)));
        out.value_path(self.name, &self.type_args).then_some(())
    }

    pub(super) fn arguments(&self, out: &mut Assembly) -> Option<()> {
        for (index, p) in self
            .params
            .children()
            .filter(|p| p.kind() == K::Param)
            .enumerate()
        {
            if index != 0 {
                out.comma();
                out.space(" ");
            }
            if !out.forward_argument(self.text, p) {
                return None;
            }
        }
        Some(())
    }
}

/// A contract over this function's own binders can be resolved afresh
/// with the copied signature. Other paths require a definition-site
/// binding. Never fall back to looking up their spelling in the caller.
pub(super) fn local_proofs(uses: &Uses, decl: Node<'_>, clause: Node<'_>) -> Option<()> {
    for node in clause.subtree().filter(|n| !n.is_token()) {
        match node.kind() {
            K::Needs
            | K::Gives
            | K::ProofType
            | K::ParenExpr
            | K::BinExpr
            | K::PrefixExpr
            | K::Lit
            | K::PathSeg => {}
            K::ProveExpr if node.index() == clause.index() && one(node)?.kind() == K::ParenExpr => {
            }
            K::ContractItem if one(node)?.kind() == K::ProofType => {}
            K::PathExpr
                if node.only_child()?.only_child()?.kind() == K::Ident
                    && matches!(binding(uses, node), Some(Def::Local(l))
                    if matches!(l.kind, LocalKind::Param | LocalKind::Result)
                        && (decl.index()..decl.end_index()).contains(&l.decl)) => {}
            _ => return None,
        }
    }
    Some(())
}
