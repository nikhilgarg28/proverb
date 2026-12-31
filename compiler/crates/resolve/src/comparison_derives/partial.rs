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
    let mut pattern = Tokens::default();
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
        pattern.splice(&quote!([field] ","));
        if derived(world, id, ty) {
            fields.splice(&quote!([vis] [field] ": std::partial::Partial<" [t] ">,"));
            empty.splice(&quote!([field] ":" [t] "::uninit(),"));
            nothing.splice(&quote!([field] ":" [t] "::nothing(),"));
            full.splice(&quote!([t] "::full(p." [field] ")"));
            opened.splice(&quote!([field] ":" [t] "::opened(v." [field] "),"));
            value.splice(&quote!([field] ":" [t] "::value(p." [field] ", _),"));
            finish.splice(&quote!([field] ":" [field] ".finish(),"));
        } else {
            fields.splice(&quote!([vis] [field] ": std::partial::Slot<" [t] ">,"));
            empty.splice(&quote!([field] ": std::partial::Slot::Uninit,"));
            nothing.splice(&quote!([field] ": std::partial::Slot::Uninit,"));
            full.splice(&quote!("matches!(p." [field] ", std::partial::Slot::Init(_))"));
            opened.splice(&quote!([field] ": std::partial::Slot::Init(v." [field] "),"));
            value.splice(&quote!([field] ": match p." [field] "{ std::partial::Slot::Init(x) => x, std::partial::Slot::Uninit => unreachable(_), },"));
            finish.splice(&quote!([field] ": match" [field] "{ std::partial::Slot::Init(x) => x, std::partial::Slot::Uninit => unreachable(_), },"));
        }
    }
    if full.is_empty() {
        full = quote!("true");
    }
    Some(quote!(
        [public] "struct" [companion] [written] "{" [fields] "}"
        "impl" [written] [interface] "for" [original] [args] "{"
        "type Partial =" [companion] [args] ";"
        "fn uninit() -> (p:" [companion] [args] ") gives(@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} }"
        "open logic fn nothing() -> Snap<" [companion] [args] "> {" [companion] "{" [nothing] "} }"
        "open logic fn full(p: Snap<" [companion] [args] ">) -> Prop {" [full] "}"
        "open logic fn opened(v: Snap<Self>) -> Snap<" [companion] [args] "> {" [companion] "{" [opened] "} }"
        "open logic fn value(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> Snap<Self> {" [original] "{" [value] "} }"
        "logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v))) { _ }"
        "logic fn closes(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> @(Self::opened(Self::value(p,h)) === p) { _ }"
        "logic fn returns(v: Snap<Self>) -> @(Self::value(Self::opened(v), Self::opens(v)) === v) { _ }"
        "}"
        "impl" [written] [companion] [args] "{"
        [public] "fn finish(self) -> (v:" [original] [args] ") needs(@(" [original] [args] "::full(self))) gives(@(" [original] [args] "::opened(v) === self)) {"
        "let" [companion] "{" [pattern] "} = self;" [original] "{" [finish] "} } }"
    ))
}
