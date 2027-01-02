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

// Keep the leaf contracts and returned proofs in the same declaration
// order, including when a nested finish supplies several proofs.
#[derive(Default)]
struct Leaves {
    library: Tokens,
    needs: Tokens,
    empty: Tokens,
    init_steps: Tokens,
    init_args: Tokens,
    filled: Tokens,
    proofs: Tokens,
    count: usize,
}

impl Leaves {
    fn array(&mut self, path: &Tokens, n: &Tokens) {
        let lib = &self.library;
        self.needs.splice(&quote!("@(forall |i: Nat| i <" [n] "==> matches!(snap!(self)." [path] "[i]," [lib] "::partial::Slot::Init(_))),"));
        let empty = quote!("@(forall |i: Nat| i <" [n] "==> snap!(p)." [path] "[i] ===" [lib] "::partial::Slot::Uninit)");
        let proof = Tokens::ident(format!("empty{}", self.count));
        self.empty.splice(&quote!([empty] ","));
        self.init_steps
            .splice(&quote!("let" [proof] ":" [empty] "= _;"));
        self.init_args.splice(&quote!([proof] ","));
        self.filled.splice(&quote!(", @(forall |i: Nat| i <" [n] "==> snap!(self)." [path] "[i] ===" [lib] "::partial::Slot::Init(snap!(v)." [path] "[i]))"));
        self.proofs.splice(&quote!(", _"));
        self.count += 1;
    }

    fn add(&mut self, path: &Tokens) {
        let lib = &self.library;
        self.needs
            .splice(&quote!("@(matches!(self." [path] ", " [lib] "::partial::Slot::Init(_))),"));
        self.empty
            .splice(&quote!("@(p." [path] "=== " [lib] "::partial::Slot::Uninit),"));
        self.init_args.splice(&quote!("_,"));
        // State the equality in the field's model. For example a caller
        // asking about a u32 field needs the number, not its snapshot.
        self.filled.splice(&quote!(
            ", @(match self." [path] "{ " [lib] "::partial::Slot::Init(payload) => v."
            [path] "=== payload, " [lib] "::partial::Slot::Uninit => false, })"
        ));
        self.proofs.splice(&quote!(", _"));
        self.count += 1;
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
    bindings: &mut Tokens,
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
            let empty = nested_empty(world, from, child, &leaf, leaves, bindings, visiting)?;
            quote!([partial] "{" [empty] "}")
        } else {
            let proof = Tokens::ident(format!("leaf{}", leaves.count));
            bindings.splice(&quote!(","[proof]));
            if ty.kind() == K::ArrayType {
                let n = Tokens::capture(ty.children().filter(|c| !c.is_token()).nth(1)?, &input);
                leaves.array(&leaf, &n);
                let lib = &leaves.library;
                quote!("[" [lib] "::partial::Slot::Uninit;" [n] "]")
            } else {
                leaves.add(&leaf);
                let lib = &leaves.library;
                quote!([lib] "::partial::Slot::Uninit")
            }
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
    let mut opens = quote!("let p = Self::opened(v);");
    let mut originals = Vec::new();
    let mut scalar_equalities = Tokens::default();
    let mut has_array = false;
    let mut full_fields = Tokens::default();
    let mut close_args = Tokens::default();
    let mut finish_args = Tokens::default();
    let mut moves = Tokens::default();
    let mut leaves = Leaves {
        library: quote!([lib]),
        ..Leaves::default()
    };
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
        let forward;
        let returned;
        let condition;
        let proof;
        finish_args.splice(&quote!([evidence] ","));
        if let Some(child) = derived(world, id, ty) {
            returned = quote!([lib] "::logical::sym(" [t] "::returns(v." [field] "))");
            // Name a local companion directly. An unresolved associated
            // projection can otherwise include this very struct among its
            // potential representations during the size-cycle check.
            slot = companion_path(world, file.module, child, ty, input, false)?;
            let constructor = companion_path(world, file.module, child, ty, input, true)?;
            image = quote!([t] "::opened(v." [field] ")");
            let mut bindings = Tokens::default();
            let nested = nested_empty(
                world,
                file.module,
                child,
                &field,
                &mut leaves,
                &mut bindings,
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
            condition = quote!([t] "::full(p." [field] ")");
            proof = quote!([t] "::opens(v." [field] ")");
            opened.splice(&quote!([field] ":" [t] "::opened(v." [field] "),"));
            value.splice(&quote!([field] ":" [t] "::value(p." [field] "," [ready] "),"));
            moves.splice(
                &quote!("let" [part] "# (" [evidence] [bindings] ") = self." [field] ".finish();"),
            );
        } else if ty.kind() == K::ArrayType {
            let mut children = ty.children().filter(|c| !c.is_token());
            let elem = Tokens::capture(children.next()?, input);
            let n = Tokens::capture(children.next()?, input);
            let params = quote!("<" [elem] "," [n] ">");
            let partial = quote!([lib] "::partial");
            slot = quote!("[" [partial] "::Slot<" [elem] ">;" [n] "]");
            image = quote!([partial] "::internal_opened" [params] "(v." [field] ")");
            leaves.array(&field, &n);
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ": [" [partial] "::Slot::Uninit;" [n] "],"));
            nothing.splice(&quote!([field] ": snap!([" [partial] "::Slot::Uninit;" [n] "]),"));
            condition = quote!("(forall |i: Nat| i <" [n] "==> matches!(p." [field] "[i]," [partial] "::Slot::Init(_)))");
            opened.splice(&quote!([field] ":" [image] ","));
            value.splice(&quote!([field] ":" [partial] "::internal_array_value" [params] "(p." [field] ", _),"));
            proof = quote!([partial] "::internal_array_opens" [params] "(v." [field] ")");
            has_array = true;
            returned = quote!([lib] "::logical::sym(" [partial] "::internal_array_returns" [params] "(v." [field] "))");
            close_args.splice(
                &quote!([partial] "::internal_array_closes" [params] "(p." [field] ", _),"),
            );
            equations.splice(&quote!([evidence] ": @(" [image] "=== p." [field] "),"));
            forward = quote!([lib] "::logical::sym(" [evidence] ")");
            let point = Tokens::ident(format!("point{}", parts.len()));
            moves.splice(&quote!("let" [part] "# (" [point] ") = self." [field] ".finish();"
                "let" [evidence] "=" [partial] "::internal_array_image" [params] "(p." [field] ",snap!(" [part] ")," [point] ");"));
        } else {
            // internal_apply learns its two arguments from the equation.
            // A hole alone does not name either field.
            returned = Tokens::ident(format!("same{}", parts.len()));
            scalar_equalities
                .splice(&quote!("let" [returned] ": @(p." [field] "=== q." [field] ") = _;"));
            slot = quote!([lib] "::partial::Slot<" [t] ">");
            image = quote!([lib] "::partial::Slot::Init(v." [field] ")");
            leaves.add(&field);
            close_args
                .splice(&quote!([lib] "::partial::internal_recover<" [t] ">(p." [field] ", _),"));
            fields.splice(&quote!([vis] [field] ":" [slot] ","));
            empty.splice(&quote!([field] ": " [lib] "::partial::Slot::Uninit,"));
            nothing.splice(&quote!([field] ": " [lib] "::partial::Slot::Uninit,"));
            condition = quote!("matches!(p." [field] ", " [lib] "::partial::Slot::Init(_))");
            proof = quote!("_");
            opened.splice(&quote!([field] ": " [lib] "::partial::Slot::Init(v." [field] "),"));
            value.splice(
                &quote!([field] ": " [lib] "::partial::internal_slot_value<" [t] ">(p." [field] ", _),"),
            );
            moves.splice(&quote!("let" [part] "# (" [evidence] ") = " [lib] "::partial::internal_into_value(self." [field] ");"));
            equations.splice(&quote!([evidence] ": @(p." [field] "===" [image] "),"));
            forward = evidence;
        }
        full.splice(&condition);
        // State each conjunct about the same opened record. The array
        // lemma alone names the wrapping function, not the projection
        // in full(p), and a scalar needs its own Init fact.
        opens.splice(&quote!("let" [part] ": @(" [condition] ") =" [proof] ";"));
        finish.splice(&quote!([field] ":" [part] ","));
        originals.push((quote!([field]), t, returned));
        parts.push((field, slot, forward));
    }
    let Leaves {
        needs,
        empty: guarantees,
        init_steps,
        init_args,
        filled,
        proofs,
        ..
    } = leaves;
    let restore = restore_proof(
        lib,
        &companion,
        &quote!("let q: Snap<Self> =" [original] [args] "::opened(v);"),
        &parts,
    );
    if !has_array {
        opens = Tokens::default();
    }
    let returns = if has_array {
        restore_proof(
            lib,
            &original,
            &quote!(
                "let p = v; let q = Self::value(Self::opened(v), Self::opens(v));"
                    [scalar_equalities]
            ),
            &originals,
        )
    } else {
        quote!("_")
    };
    if full.is_empty() {
        full = quote!("true");
    }
    // The trait signature requires exactly one guarantee. Only an
    // inherent wrapper can also state the empty facts for each leaf.
    // An author's own uninit always takes precedence.
    let init = if init_steps.is_empty() {
        quote!([companion] "{" [empty] "}")
    } else {
        quote!("let p =" [companion] "{" [empty] "};"
            "let eq: @(snap!(p) === Self::nothing()) = _;"
            [init_steps] "p # (" [init_args] "eq)")
    };
    let constructor = if own_uninit {
        Tokens::default()
    } else {
        quote!(
        "impl" [written] [original] [args] "{"
        [public] "fn uninit() -> (p:" [companion] [args] ") gives(" [guarantees] "@(snap!(p) === Self::nothing())) {"
        [init] "} }"
        )
    };
    Some(quote!(
        [repr] [public] "struct" [companion] [written] "{" [fields] "}"
        [constructor]
        "impl" [written] [interface] "for" [original] [args] "{"
        "type Partial =" [companion] [args] ";"
        "fn uninit() -> (p:" [companion] [args] ") gives(@(snap!(p) === Self::nothing())) {"
        [companion] "{" [empty] "} }"
        "open logic fn nothing() -> Snap<" [companion] [args] "> {" [companion] "{" [nothing] "} }"
        "open logic fn full(p: Snap<" [companion] [args] ">) -> Prop {" [full] "}"
        "open logic fn opened(v: Snap<Self>) -> Snap<" [companion] [args] "> {" [companion] "{" [opened] "} }"
        "open logic fn value(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> Snap<Self> {" [full_fields] [original] "{" [value] "} }"
        "logic fn opens(v: Snap<Self>) -> @(Self::full(Self::opened(v))) {" [opens] "_ }"
        "logic fn closes(p: Snap<" [companion] [args] ">, h: @(Self::full(p))) -> @(Self::opened(Self::value(p,h)) === p) {"
        [full_fields] [companion] [args] "::restore(p, Self::value(p,h)," [close_args] ") }"
        "logic fn returns(v: Snap<Self>) -> @(Self::value(Self::opened(v), Self::opens(v)) === v) {" [returns] " }"
        "}"
        "impl" [written] [companion] [args] "{"
        "logic fn restore(p: Snap<Self>, v: Snap<" [original] [args] ">," [equations] ") -> @("
        [original] [args] "::opened(v) === p) {" [restore] "}"
        [public] "fn finish(self) -> (v:" [original] [args] ") needs(" [needs] ") gives(@(" [original] [args] "::opened(snap!(v)) === snap!(self))" [filled] ") {"
        "let p = snap!(self);" [moves] "let out =" [original] "{" [finish] "};"
        "let eq: @(" [original] [args] "::opened(snap!(out)) === p) = Self::restore(p, snap!(out)," [finish_args] ");"
        "out # (eq" [proofs] ") } }"
    ))
}

// Apply the same curried record constructor to equal fields. Each
// congruence uses just the preceding functions and one field equation.
// The constructor and its type occur once, even in a wide record.
fn restore_proof(
    lib: &Tokens,
    companion: &Tokens,
    bindings: &Tokens,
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
        [bindings]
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
                &quote!("let q = Row::opened(v);"),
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
