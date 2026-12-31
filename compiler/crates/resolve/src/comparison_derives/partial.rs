//! Expand a derived partial into checked declarations in its own module.
//! Capture types and names from the declaration, including field visibility.
use crate::{Def, File, FileId, World};
use proverb_syntax::{
    Kind as K, Node,
    expansion::{Input, Tokens},
    quote,
};

fn visibility(n: Node<'_>, input: &Input<'_>) -> Tokens {
    n.child(K::Vis)
        .map(|t| Tokens::capture(t, input))
        .unwrap_or_default()
}

fn derived(world: &World, file: FileId, ty: Node<'_>) -> bool {
    if ty.kind() != K::PathType {
        return false;
    }
    let Some(Def::Item(id)) = crate::resolve::derive_paths(world, file, &[ty])
        .first()
        .copied()
    else {
        return false;
    };
    let item = world.item(id);
    let decl = world.file(item.file).parsed.tree.node(item.node);
    let requests: Vec<_> = decl
        .child(K::Bounds)
        .into_iter()
        .flat_map(|b| b.children())
        .filter_map(|b| b.child(K::PathType))
        .collect();
    let partible = world.std_item("partial", "Partible");
    crate::resolve::derive_paths(world, item.file, &requests)
        .into_iter()
        .any(|d| matches!(d, Def::Item(i) if Some(i) == partible))
}

pub(super) fn expand(
    world: &World,
    file: &File,
    decl: Node<'_>,
    input: &Input<'_>,
    path: Node<'_>,
) -> Option<Tokens> {
    let id = FileId(input.file);
    let name = decl.child(K::Ident)?;
    let companion = Tokens::ident(format!("{}Partial", name.text(input)));
    let original = Tokens::capture(name, input);
    let interface = Tokens::capture(path, input);
    let public = visibility(decl, input);
    let params = decl.child(K::Generics);
    let written = params
        .map(|p| Tokens::capture(p, input))
        .unwrap_or_default();
    let mut args = Tokens::default();
    if let Some(params) = params {
        args.splice(&quote!("<"));
        for p in params.children().filter(|n| n.kind() == K::GenericParam) {
            args.splice(&quote!([Tokens::capture(p.child(K::Ident)?, input)] ","));
        }
        args.splice(&quote!(">"));
    }
    let mut fields = Tokens::default();
    let mut empty = Tokens::default();
    let mut nothing = Tokens::default();
    let mut full = Tokens::default();
    let mut opened = Tokens::default();
    let mut value = Tokens::default();
    let mut parts = Vec::new();
    let mut equations = Tokens::default();
    let mut close_args = Tokens::default();
    let mut finish_args = Tokens::default();
    let mut moves = Tokens::default();
    let mut guarantees = Tokens::default();
    let mut needs = Tokens::default();
    let mut finish = Tokens::default();
    for f in decl
        .child(K::FieldList)?
        .children()
        .filter(|f| f.kind() == K::Field)
    {
        let ty = f.children().find(|n| n.kind().is_type_node())?;
        if ty.kind() == K::ProofType
            || !world.visibility_scope_covers(
                world.visibility_of(id, f),
                file.module,
                world.visibility_of(id, decl),
                id,
            )
        {
            return None;
        }
        let field = Tokens::capture(f.child(K::Ident)?, input);
        let t = Tokens::capture(ty, input);
        let vis = visibility(f, input);
        if !full.is_empty() {
            full.splice(&quote!("&&"));
        }
        let evidence = Tokens::ident(format!("eq{}", parts.len()));
        let part = Tokens::ident(format!("part{}", parts.len()));
        let slot;
        let image;
        if derived(world, id, ty) {
            // Name a local companion directly. An unresolved associated
            // projection can otherwise include this very struct among its
            // potential representations during the size-cycle check.
            slot = if ty
                .text(input)
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_')
            {
                Tokens::ident(format!("{}Partial", ty.text(input)))
            } else {
                quote!("std::partial::Partial<" [t] ">")
            };
            finish_args.splice(&quote!("std::logical::sym(" [evidence] "),"));
            image = quote!([t] "::opened(v." [field] ")");
            needs.splice(&quote!("@(" [t] "::full(self." [field] ")),"));
            close_args.splice(&quote!("std::logical::sym(" [t] "::closes(p." [field] ",_)),"));

            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ":" [t] "::uninit(),"));
            nothing.splice(&quote!([field] ":" [t] "::nothing(),"));
            full.splice(&quote!([t] "::full(p." [field] ")"));
            opened.splice(&quote!([field] ":" [t] "::opened(v." [field] "),"));
            value.splice(&quote!([field] ":" [t] "::value(p." [field] ", _),"));
            moves.splice(&quote!("let" [part] "# (" [evidence] ") = self." [field] ".finish();"));
            guarantees.splice(&quote!("@(snap!(p." [field] ") ===" [t] "::nothing()),"));
        } else {
            slot = quote!("std::partial::Slot<" [t] ">");
            finish_args.splice(&quote!([evidence] ","));
            image = quote!("std::partial::Slot::Init(v." [field] ")");
            needs.splice(&quote!("@(matches!(self." [field] ", std::partial::Slot::Init(_))),"));
            close_args.splice(&quote!("std::partial::recover<" [t] ">(p." [field] ", _),"));
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ": std::partial::Slot::Uninit,"));
            nothing.splice(&quote!([field] ": std::partial::Slot::Uninit,"));
            full.splice(&quote!("matches!(p." [field] ", std::partial::Slot::Init(_))"));
            opened.splice(&quote!([field] ": std::partial::Slot::Init(v." [field] "),"));
            value.splice(&quote!([field] ": std::partial::slot_value<" [t] ">(p." [field] ", _),"));
            moves.splice(&quote!("let" [part] "# (" [evidence] ") = std::partial::into_value(self." [field] ");"));
            guarantees.splice(&quote!("@(p." [field] "=== std::partial::Slot::Uninit),"));
        }
        equations.splice(&quote!([evidence] ": @(p." [field] "===" [image] "),"));
        finish.splice(&quote!([field] ":" [part] ","));
        parts.push((field, slot, image, evidence));
    }
    // Rebuild the original one equality at a time. Each substitution
    // changes one field of the partial snapshot. The first and last
    // equalities use struct eta and the definition of opened.
    let mut restore = Tokens::default();
    let mut last = quote!("_");
    for (i, (_, slot, _, evidence)) in parts.iter().enumerate() {
        let mut before = Tokens::default();
        let mut after = Tokens::default();
        for (j, (name, _, image, _)) in parts.iter().enumerate() {
            let old = quote!("p."[name]);
            let a = if j < i { image } else { &old };
            let b = if j <= i { image } else { &old };
            let bound = quote!("k");
            let a = if j == i { &bound } else { a };
            before.splice(&quote!([name] ":" [a] ","));
            after.splice(&quote!([name] ":" [b] ","));
        }
        let eq = Tokens::ident(format!("step{i}"));
        restore.splice(&quote!(
            "let" [eq] ": @(p ===" [companion] "{" [after] "}) = std::logical::subst("
            [evidence] ", |k: Snap<" [slot] ">| p ===" [companion] "{" [before] "}," [last] ");"
        ));
        last = eq;
    }
    if parts.is_empty() {
        restore = quote!("_");
    } else {
        restore.splice(&quote!("std::logical::sym(" [last] ")"));
    }
    if full.is_empty() {
        full = quote!("true");
    }
    Some(quote!(
        [public] "struct" [companion] [written] "{" [fields] "}"
        "impl" [written] [original] [args] "{"
        [public] "fn uninit() -> (p:" [companion] [args] ") gives(" [guarantees] "@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} } }"
        "impl" [written] [interface] "for" [original] [args] "{"
        "type Partial =" [companion] [args] ";"
        "fn uninit() -> (p:" [companion] [args] ") gives(@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} }"
        "open logic fn nothing() -> Snap<" [companion] [args] "> {" [companion] "{" [nothing] "} }"
        "open logic fn full(p: Snap<" [companion] [args] ">) -> Prop {" [full] "}"
        "open logic fn opened(v: Snap<Self>) -> Snap<" [companion] [args] "> {" [companion] "{" [opened] "} }"
        "open logic fn value(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> Snap<Self> {" [original] "{" [value] "} }"
        "logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v))) { _ }"
        "logic fn closes(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> @(Self::opened(Self::value(p,h)) === p) {"
        [companion] [args] "::restore(p, Self::value(p,h)," [close_args] ") }"
        "logic fn returns(v: Snap<Self>) -> @(Self::value(Self::opened(v), Self::opens(v)) === v) { _ }"
        "}"
        "impl" [written] [companion] [args] "{"
        "logic fn restore(p: Snap<Self>, v: Snap<" [original] [args] ">," [equations] ") -> @("
        [original] [args] "::opened(v) === p) {" [restore] "}"
        [public] "fn finish(self) -> (v:" [original] [args] ") needs(" [needs] ") gives(@(" [original] [args] "::opened(snap!(v)) === snap!(self))) {"
        "let p = snap!(self);" [moves] "let out =" [original] "{" [finish] "};"
        "let eq: @(" [original] [args] "::opened(snap!(out)) === p) = Self::restore(p, snap!(out)," [finish_args] ");"
        "out # (eq) } }"
    ))
}
