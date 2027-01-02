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

fn derived(world: &World, file: FileId, ty: Node<'_>) -> Option<crate::ItemId> {
    if ty.kind() != K::PathType {
        return None;
    }
    let Some(Def::Item(id)) = crate::resolve::derive_paths(world, file, &[ty])
        .first()
        .copied()
    else {
        return None;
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
        .then_some(id)
}

// Resolve the companion relative to the module receiving the expansion.
// An import may bind Inner as Core without bringing InnerPartial into
// scope, and a local CorePartial can have an unrelated definition.
fn companion_path(
    world: &World,
    from: crate::ModuleId,
    child: crate::ItemId,
    ty: Node<'_>,
    input: &Input<'_>,
    constructor: bool,
) -> Option<Tokens> {
    let item = world.item(child);
    let mut path = Tokens::default();
    if item.module != from {
        let here = world.module(from);
        let there = world.module(item.module);
        if here.package == there.package {
            path.splice(&quote!("crate::"));
        } else {
            for (_, alias, _) in world.dependency_path(here.package, there.package)? {
                path.splice(&quote!([Tokens::ident(alias)] "::"));
            }
        }
        for name in there.path.iter().skip(1) {
            path.splice(&quote!([Tokens::ident(name)] "::"));
        }
    }
    path.splice(&Tokens::ident(format!("{}Partial", item.name)));
    if !constructor
        && let Some(segment) = ty.children().filter(|n| n.kind() == K::PathSeg).last()
        && let Some(args) = segment.child(K::GenericArgs)
    {
        path.splice(&Tokens::capture(args, input));
    }
    Some(path)
}

// Return the leaf contracts in declaration order.
#[derive(Default)]
struct Leaves {
    library: Tokens,
    empty: Tokens,
    filled: Tokens,
    proofs: Tokens,
    projections: Tokens,
}

impl Leaves {
    fn add(&mut self, path: &Tokens) {
        let lib = &self.library;
        self.empty
            .splice(&quote!("@(p." [path] "=== " [lib] "::partial::Slot::Uninit),"));
        // State the equality in the field's model. For example a caller
        // asking about a u32 field needs the number, not its snapshot.
        self.filled.splice(&quote!(
            ", @(match self." [path] "{ " [lib] "::partial::Slot::Init(payload) => v."
            [path] "=== payload, " [lib] "::partial::Slot::Uninit => false, })"
        ));
        self.projections.splice(&quote!(
            "let _proj: @(before." [path] "===" [lib] "::partial::Slot::Init(snap!(out)." [path] ")) ="
            [lib] "::logical::congr(back, |q: Snap<Self>| q." [path] ");"
        ));
        self.proofs.splice(&quote!(", _"));
    }
}

// A call only supplies the equalities it declares. Expose the same leaf
// contracts through an enclosing struct, so writing p.a.x and calling
// p.a.finish() use the same evidence as writing and finishing a directly.
fn nested_empty(
    world: &World,
    from: crate::ModuleId,
    id: crate::ItemId,
    path: &Tokens,
    leaves: &mut Leaves,
    visiting: &mut Vec<crate::ItemId>,
) -> Option<Tokens> {
    if visiting.contains(&id) {
        return None;
    }
    visiting.push(id);
    let item = world.item(id);
    let file = world.file(item.file);
    let input = file.input(item.file);
    let decl = file.parsed.tree.node(item.node);
    let mut fields = Tokens::default();
    for f in decl
        .child(K::FieldList)?
        .children()
        .filter(|f| f.kind() == K::Field)
    {
        let ty = f.children().find(|n| n.kind().is_type_node())?;
        let name = Tokens::capture(f.child(K::Ident)?, &input);
        let leaf = quote!([path] "." [name]);
        let init = if let Some(child) = derived(world, item.file, ty) {
            let partial = companion_path(world, from, child, ty, &input, true)?;
            let empty = nested_empty(world, from, child, &leaf, leaves, visiting)?;
            quote!([partial] "{" [empty] "}")
        } else {
            leaves.add(&leaf);
            let lib = &leaves.library;
            quote!([lib] "::partial::Slot::Uninit")
        };
        fields.splice(&quote!([name] ":" [init] ","));
    }
    visiting.pop();
    Some(fields)
}

// Look up inherent declarations once per expanding file, including
// implementations in sibling files of the same module.
pub(super) fn own_uninit(world: &World, file: &File) -> std::collections::HashSet<String> {
    let mut names = std::collections::HashSet::new();
    for &id in &world.module(file.module).files {
        let source = world.file(id);
        if !source.text.contains("uninit") {
            continue;
        }
        let receivers: Vec<_> = source
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| n.kind() == K::ImplItem && n.child(K::For).is_none())
            .filter(|n| {
                n.child(K::ItemList).is_some_and(|list| {
                    list.children().any(|item| {
                        matches!(item.kind(), K::FnItem | K::ConstItem)
                            && item
                                .child(K::Ident)
                                .is_some_and(|name| name.text(&source.text) == "uninit")
                    })
                })
            })
            .filter_map(|n| n.child(K::PathType))
            .collect();
        for receiver in crate::resolve::derive_paths(world, id, &receivers) {
            if let Def::Item(item) = receiver
                && world.item(item).module == file.module
            {
                names.insert(world.item(item).name.clone());
            }
        }
    }
    names
}

pub(super) fn expand(
    world: &World,
    file: &File,
    decl: Node<'_>,
    input: &Input<'_>,
    path: Node<'_>,
    own_uninit: bool,
    lib: &Tokens,
) -> Option<Tokens> {
    let id = FileId(input.file);
    if crate::resolve::depends_on_field(world, id, decl) {
        // types reports partial.derive.reject at the original request.
        return None;
    }
    let name = decl.child(K::Ident)?;
    let companion = Tokens::ident(format!("{}Partial", name.text(input)));
    let original = Tokens::capture(name, input);
    let interface = Tokens::capture(path, input);
    let public = visibility(decl, input);
    let mut repr = Tokens::default();
    for attr in decl.children().filter(|n| n.kind() == K::Attr) {
        if attr
            .child(K::Ident)
            .is_some_and(|n| n.text(input) == "repr")
        {
            repr.splice(&Tokens::capture(attr, input));
        }
    }
    let params = decl.child(K::Generics);
    let written = params
        .map(|p| Tokens::capture(p, input))
        .unwrap_or_default();
    let constraints = decl
        .child(K::WhereClause)
        .map(|clause| Tokens::capture(clause, input))
        .unwrap_or_default();
    let mut args = Tokens::default();
    if let Some(params) = params {
        args.splice(&quote!("<"));
        for p in params
            .children()
            .filter(|n| matches!(n.kind(), K::GenericParam | K::ConstParam))
        {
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
    let mut full_fields = Tokens::default();
    let mut close_args = Tokens::default();
    let mut images = Tokens::default();
    let relation = quote!([lib] "::partial::reinterprets");
    let mut leaves = Leaves {
        library: quote!([lib]),
        ..Leaves::default()
    };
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
        let slot;
        let image;
        let forward;
        let obtain;
        let project;
        if let Some(child) = derived(world, id, ty) {
            // Name a local companion directly. An unresolved associated
            // projection can otherwise include this very struct among its
            // potential representations during the size-cycle check.
            slot = companion_path(world, file.module, child, ty, input, false)?;
            let constructor = companion_path(world, file.module, child, ty, input, true)?;
            project = quote!([t] "::opened(x)");
            obtain = quote!([t] "::converts()");
            image = quote!([t] "::opened(v." [field] ")");
            let nested = nested_empty(
                world,
                file.module,
                child,
                &field,
                &mut leaves,
                &mut Vec::new(),
            )?;
            let ready = Tokens::ident(format!("ready{}", parts.len()));
            full_fields.splice(&quote!("let" [ready] ": @(" [t] "::full(p." [field] ")) = _;"));
            close_args.splice(&quote!([t] "::closes(p." [field] "," [ready] "),"));
            equations.splice(&quote!([evidence] ": @(" [image] "=== p." [field] "),"));
            forward = quote!([lib] "::logical::sym(" [evidence] ")");
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ":" [constructor] "{" [nested] "},"));
            nothing.splice(&quote!([field] ":" [t] "::nothing(),"));
            full.splice(&quote!([t] "::full(p." [field] ")"));
            opened.splice(&quote!([field] ":" [t] "::opened(v." [field] "),"));
            value.splice(&quote!([field] ":" [t] "::value(p." [field] "," [ready] "),"));
        } else {
            slot = quote!([lib] "::partial::Slot<" [t] ">");
            project = quote!([lib] "::partial::Slot::Init(x)");
            obtain = quote!([lib] "::partial::slot_image<" [t] ">()");
            image = quote!([lib] "::partial::Slot::Init(v." [field] ")");
            leaves.add(&field);
            close_args
                .splice(&quote!([lib] "::partial::internal_recover<" [t] ">(p." [field] ", _),"));
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ": " [lib] "::partial::Slot::Uninit,"));
            nothing.splice(&quote!([field] ": " [lib] "::partial::Slot::Uninit,"));
            full.splice(&quote!("matches!(p." [field] ", " [lib] "::partial::Slot::Init(_))"));
            opened.splice(&quote!([field] ": " [lib] "::partial::Slot::Init(v." [field] "),"));
            value.splice(
                &quote!([field] ": " [lib] "::partial::internal_slot_value<" [t] ">(p." [field] ", _),"),
            );
            equations.splice(&quote!([evidence] ": @(p." [field] "===" [image] "),"));
            forward = evidence;
        }
        // Lift each field law to a law on snapshots of the whole record.
        let laws = Tokens::ident(format!("_laws{}", parts.len()));
        let to = Tokens::ident(format!("to{}", parts.len()));
        let from = Tokens::ident(format!("from{}", parts.len()));
        let up = Tokens::ident(format!("_up{}", parts.len()));
        let down = Tokens::ident(format!("_down{}", parts.len()));
        images.splice(&quote!(
            "let" [laws] "=" [obtain] ";"
            "let" [to] ": @(forall |x: Snap<" [t] ">|" [relation] "<" [t] "," [slot] ">(x," [project] ")) = _;"
            "let" [from] ": @(forall |x: Snap<" [t] ">|" [relation] "<" [slot] "," [t] ">(" [project] ",x)) = _;"
            "let" [up] ": @(forall |v: Snap<Self>|" [relation] "<" [t] "," [slot] ">(v." [field] "," [image] ")) = |v: Snap<Self>|" [to] "(v." [field] ");"
            "let" [down] ": @(forall |v: Snap<Self>|" [relation] "<" [slot] "," [t] ">(" [image] ",v." [field] ")) = |v: Snap<Self>|" [from] "(v." [field] ");"
        ));
        parts.push((field, slot, forward));
    }
    let Leaves {
        empty: guarantees,
        filled,
        proofs,
        projections,
        ..
    } = leaves;
    let restore = restore_proof(lib, &companion, &original, &args, &parts);
    if full.is_empty() {
        full = quote!("true");
    }
    // The trait signature requires exactly one guarantee. Only an
    // inherent wrapper can also state the empty facts for each leaf.
    // An author's own uninit always takes precedence.
    let constructor = if own_uninit {
        Tokens::default()
    } else {
        quote!(
        "impl" [written] [original] [args] [constraints] "{"
        [public] "fn uninit() -> (p:" [companion] [args] ") gives(" [guarantees] "@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} } }"
        )
    };
    let partial = quote!([companion][args]);
    let size = quote!([lib] "::mem::layout_size");
    let align = quote!([lib] "::mem::layout_align");
    let show = quote!([lib] "::partial::internal_images");
    let converts = quote!(
        "#[attr(Erase)] fn converts() -> ("
        "to: @(forall |v: Snap<Self>|" [relation] "<Self," [partial] ">(v, Self::opened(v))),"
        "from: @(forall |v: Snap<Self>|" [relation] "<" [partial] ", Self>(Self::opened(v), v)),"
        "size: @(" [size] "<" [partial] ">() ===" [size] "<Self>()),"
        "align: @(" [align] "<" [partial] ">() ===" [align] "<Self>()),"
        ") {" [images]
        // Give the layout rule a literal record so it can project the
        // same field terms as the lifted proofs above.
        "let _ # (_up) =" [show] "<Self, Self," [partial] ">(|v: Snap<Self>| v, |v: Snap<Self>|" [companion] "{" [opened] "});"
        "let _ # (_down) =" [show] "<Self," [partial] ", Self>(|v: Snap<Self>|" [companion] "{" [opened] "}, |v: Snap<Self>| v);"
        "let up: @(forall |v: Snap<Self>|" [relation] "<Self," [partial] ">(v, Self::opened(v))) = _;"
        "let down: @(forall |v: Snap<Self>|" [relation] "<" [partial] ", Self>(Self::opened(v), v)) = _;"
        "let sz: @(" [size] "<" [partial] ">() ===" [size] "<Self>()) = _;"
        "let al: @(" [align] "<" [partial] ">() ===" [align] "<Self>()) = _;"
        "(up, down, sz, al) }"
    );
    Some(quote!(
        [repr] [public] "struct" [companion] [written] [constraints] "{" [fields] "}"
        [constructor]
        "impl" [written] [interface] "for" [original] [args] [constraints] "{"
        "type Partial =" [companion] [args] ";"
        "fn uninit() -> (p:" [companion] [args] ") gives(@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} }"
        "open logic fn nothing() -> Snap<" [companion] [args] "> {" [companion] "{" [nothing] "} }"
        "open logic fn full(p: Snap<" [companion] [args] ">) -> Prop {" [full] "}"
        "open logic fn opened(v: Snap<Self>) -> Snap<" [companion] [args] "> {" [companion] "{" [opened] "} }"
        "open logic fn value(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> Snap<Self> {" [full_fields] [original] "{" [value] "} }"
        "logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v))) { _ }"
        "logic fn closes(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> @(Self::opened(Self::value(p,h)) === p) {"
        [full_fields] [companion] [args] "::restore(p, Self::value(p,h)," [close_args] ") }"
        "logic fn returns(v: Snap<Self>) -> @(Self::value(Self::opened(v), Self::opens(v)) === v) { _ }"
        [converts] "}"
        "impl" [written] [companion] [args] [constraints] "{"
        "logic fn restore(p: Snap<Self>, v: Snap<" [original] [args] ">," [equations] ") -> @("
        [original] [args] "::opened(v) === p) {" [restore] "}"
        [public] "fn finish(self) -> (v:" [original] [args] ") needs(@(" [original] [args] "::full(snap!(self)))) gives(@(" [original] [args] "::opened(snap!(v)) === snap!(self))" [filled] ") {"
        "let before = snap!(self);"
        "let out =" [lib] "::partial::finish<" [original] [args] ">(self);"
        "let eq: @(" [original] [args] "::opened(snap!(out)) === before) = _;"
        "let back: @(before ===" [original] [args] "::opened(snap!(out))) =" [lib] "::logical::sym(eq);"
        [projections] "out # (eq" [proofs] ") } }"
    ))
}

// Apply the same curried record constructor to equal fields. Each
// congruence uses just the preceding functions and one field equation.
// The constructor and its type occur once, even in a wide record.
fn restore_proof(
    lib: &Tokens,
    companion: &Tokens,
    original: &Tokens,
    args: &Tokens,
    parts: &[(Tokens, Tokens, Tokens)],
) -> Tokens {
    if parts.is_empty() {
        return quote!("_");
    }
    let mut signature = Tokens::default();
    let mut lambda = Tokens::default();
    let mut fields = Tokens::default();
    let mut steps = Tokens::default();
    let mut left = quote!("make");
    let mut right = quote!("make");
    let mut proof = quote!("initial");
    for (i, (field, slot, evidence)) in parts.iter().enumerate() {
        let x = Tokens::ident(format!("arg{i}"));
        signature.splice(&quote!("Snap<" [slot] "> ->"));
        lambda.splice(&quote!("|" [x] ": Snap<" [slot] ">|"));
        fields.splice(&quote!([field] ":" [x] ","));
        let a = Tokens::ident(format!("left{i}"));
        let b = Tokens::ident(format!("right{i}"));
        let h = Tokens::ident(format!("step{i}"));
        steps.splice(&quote!(
            "let" [a] "=" [left] "(p." [field] ");"
            "let" [b] "=" [right] "(q." [field] ");"
            "let" [h] ": @(" [a] "===" [b] ") = " [lib] "::partial::internal_apply("
            [left] "," [right] "," [proof] "," [evidence] ");"
        ));
        left = a;
        right = b;
        proof = h;
    }
    quote!(
        "let make:" [signature] "Snap<Self> =" [lambda] [companion] "{" [fields] "};"
        "let initial: @(make === make) = _;"
        "let q: Snap<Self> =" [original] [args] "::opened(v);"
        [steps] [lib] "::logical::sym(" [proof] ")"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restore_source_grows_linearly() {
        fn size(n: usize) -> u32 {
            let parts: Vec<_> = (0..n)
                .map(|i| {
                    (
                        Tokens::ident(format!("field{i}")),
                        quote!("std::partial::Slot<u32>"),
                        Tokens::ident(format!("eq{i}")),
                    )
                })
                .collect();
            restore_proof(
                &quote!("std"),
                &quote!("RowPartial"),
                &quote!("Row"),
                &Tokens::default(),
                &parts,
            )
            .text_len()
        }
        let small = size(32);
        let large = size(128);
        // Allow for additional digits in the field and binder names.
        // Reconstructing the whole record at each step costs about 16x.
        assert!(
            small > 0 && large > small && large < 5 * small,
            "{small} -> {large}"
        );
    }
}
