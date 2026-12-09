//! Import bindings for explicit modules, resolved before item bodies.

use crate::{Def, FileId, ItemId, ItemKind, ModuleId, Use, Vis, World, codes};
use proverb_syntax::{Diagnostic, Kind, Node, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Audience {
    Public,
    Descendants(ModuleId),
    Module(ModuleId),
    File(FileId),
}

impl Audience {
    fn declared(world: &World, module: ModuleId, file: FileId, vis: Vis) -> Self {
        match vis {
            Vis::Public => Self::Public,
            Vis::Package => {
                Self::Descendants(world.packages[world.module(module).package.0 as usize].root)
            }
            Vis::Ancestor(levels) => {
                let mut root = module;
                for _ in 0..levels {
                    root = world.parent_module(root).expect("validated ancestor");
                }
                Self::Descendants(root)
            }
            _ if world.organized_modules.contains_key(&module) => Self::Descendants(module),
            Vis::Module => Self::Module(module),
            Vis::File => Self::File(file),
        }
    }

    fn permits(self, world: &World, file: FileId) -> bool {
        let module = world.file(file).module;
        match self {
            Self::Public => true,
            Self::Descendants(root) => world.is_descendant(root, module),
            Self::Module(owner) => owner == module,
            Self::File(owner) => owner == file,
        }
    }

    fn covers(self, world: &World, other: Self) -> bool {
        match (self, other) {
            (Self::Public, _) => true,
            (_, Self::Public) => false,
            (_, Self::File(file)) => self.permits(world, file),
            (Self::Descendants(outer), Self::Descendants(inner) | Self::Module(inner)) => {
                world.is_descendant(outer, inner)
            }
            (Self::Module(outer), Self::Module(inner)) => outer == inner,
            _ => false,
        }
    }

    fn intersection(self, world: &World, other: Self) -> Option<Self> {
        if self.covers(world, other) {
            Some(other)
        } else if other.covers(world, self) {
            Some(self)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Binding {
    def: Def,
    audience: Audience,
}

#[derive(Clone, PartialEq, Eq)]
struct Imported {
    name: String,
    ty: bool,
    binding: Binding,
}

struct Leaf<'s> {
    file: FileId,
    path: Vec<Node<'s>>,
    alias: Option<Node<'s>>,
    at: Node<'s>,
    absolute: bool,
    types_only: bool,
    glob: bool,
    audience: Audience,
}

impl<'s> Leaf<'s> {
    fn text(&self, world: &'s World, node: Node<'s>) -> &'s str {
        node.text(&world.file(self.file).text)
    }

    fn module(&self, world: &World) -> ModuleId {
        world.file(self.file).module
    }

    fn span(&self) -> Span {
        self.alias
            .or_else(|| self.path.last().copied())
            .unwrap_or(self.at)
            .span()
    }
}

fn leaves<'s>(
    tree: Node<'s>,
    prefix: &[Node<'s>],
    parent_absolute: bool,
    file: FileId,
    audience: Audience,
    out: &mut Vec<Leaf<'s>>,
) {
    let absolute = parent_absolute
        || tree
            .children()
            .next()
            .is_some_and(|n| n.kind() == Kind::ColonColon);
    let mut tail: Vec<_> = tree
        .children()
        .take_while(|n| n.kind() != Kind::As)
        .filter(|n| matches!(n.kind(), Kind::Ident | Kind::SelfLower))
        .collect();
    let types_only = !prefix.is_empty()
        && tail.len() == 1
        && tail[0].kind() == Kind::SelfLower
        && tree.child(Kind::ImportList).is_none()
        && tree.child(Kind::Star).is_none();
    if types_only {
        tail.clear();
    }
    let path: Vec<_> = prefix.iter().copied().chain(tail).collect();
    if let Some(group) = tree.child(Kind::ImportList) {
        for entry in group.children().filter(|n| n.kind() == Kind::UseTree) {
            leaves(entry, &path, absolute, file, audience, out);
        }
    } else {
        let alias = tree.children().skip_while(|n| n.kind() != Kind::As).nth(1);
        out.push(Leaf {
            file,
            path,
            alias,
            at: tree,
            absolute,
            types_only,
            glob: tree.child(Kind::Star).is_some(),
            audience,
        });
    }
}

#[derive(Default)]
struct Bucket {
    named: Vec<(usize, Binding)>,
    globs: Vec<(usize, Binding)>,
}

impl Bucket {
    fn entries(&mut self, glob: bool) -> &mut Vec<(usize, Binding)> {
        if glob {
            &mut self.globs
        } else {
            &mut self.named
        }
    }
}

type Names = BTreeMap<String, [Bucket; 2]>;

#[derive(Default)]
pub(crate) struct ImportIndex {
    scopes: HashMap<ModuleId, Names>,
    pub(crate) method_traits: HashMap<ModuleId, HashSet<ItemId>>,
    pub(crate) public_items: HashSet<ItemId>,
    pub(crate) public_modules: HashSet<ModuleId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Lookup {
    Missing,
    Found(Def),
    Ambiguous,
}

#[derive(Default)]
pub(crate) struct BlockImports {
    pub(crate) locals_start: usize,
    names: Names,
}

struct Lexical<'s> {
    current: &'s Names,
    outer: &'s [BlockImports],
}

impl Lexical<'_> {
    fn candidates(&self, name: &str, ty: bool, origin: Option<usize>) -> Vec<Binding> {
        let local = block_candidates(self.current, name, ty, origin);
        if !local.is_empty() {
            return local;
        }
        self.outer
            .iter()
            .rev()
            .map(|scope| block_candidates(&scope.names, name, ty, None))
            .find(|bindings| !bindings.is_empty())
            .unwrap_or_default()
    }
}

fn block_candidates(names: &Names, name: &str, ty: bool, skip: Option<usize>) -> Vec<Binding> {
    let Some(buckets) = names.get(name) else {
        return Vec::new();
    };
    let bucket = &buckets[usize::from(ty)];
    let named: Vec<_> = bucket
        .named
        .iter()
        .filter(|(id, _)| Some(*id) != skip)
        .map(|(_, binding)| *binding)
        .collect();
    if named.is_empty() || name == "_" {
        named
            .into_iter()
            .chain(
                bucket
                    .globs
                    .iter()
                    .filter(|(id, _)| Some(*id) != skip)
                    .map(|(_, binding)| *binding),
            )
            .collect()
    } else {
        named
    }
}

fn select_binding(candidates: &[Binding]) -> Lookup {
    match candidates.first() {
        None => Lookup::Missing,
        Some(first) if candidates.iter().any(|b| b.def != first.def) => Lookup::Ambiguous,
        Some(first) => Lookup::Found(first.def),
    }
}

enum ImportError {
    Missing(Span),
    Ambiguous(Span),
    Export(Span),
    GlobTarget,
    SelfGlob,
}

#[derive(Default)]
struct ResolvedLeaf {
    imports: Vec<Imported>,
    uses: Vec<Use>,
}

fn direct(world: &World, module: ModuleId, name: &str, ty: bool) -> Vec<Binding> {
    let m = world.module(module);
    let mut found: Vec<_> = m
        .names
        .get(name)
        .into_iter()
        .flatten()
        .filter_map(|&id| {
            let item = world.item(id);
            crate::resolve::in_namespace(world, Def::Item(id), ty).then(|| Binding {
                def: Def::Item(id),
                audience: Audience::declared(world, module, item.file, item.vis),
            })
        })
        .collect();
    if ty && let Some(&child) = m.children.get(name) {
        let audience = world
            .organized_modules
            .get(&child)
            .map_or(Audience::Public, |&vis| {
                Audience::declared(world, module, m.files[0], vis)
            });
        found.push(Binding {
            def: Def::Module(child),
            audience,
        });
    }
    if found.is_empty()
        && let Some(def) = world.std_by_rule(module, name)
        && crate::resolve::in_namespace(world, def, ty)
    {
        found.push(Binding {
            def,
            audience: Audience::Public,
        });
    }
    found
}

impl ImportIndex {
    fn candidates(
        &self,
        world: &World,
        module: ModuleId,
        name: &str,
        ty: bool,
        from: FileId,
        skip: Option<usize>,
    ) -> Vec<Binding> {
        let declared = direct(world, module, name, ty);
        let scope = self.scopes.get(&module);
        let bucket = scope
            .and_then(|names| names.get(name))
            .map(|b| &b[usize::from(ty)]);
        let named = bucket
            .into_iter()
            .flat_map(|b| &b.named)
            .filter(|(origin, _)| Some(*origin) != skip);
        let shadows = name != "_" && (!declared.is_empty() || named.clone().next().is_some());
        let mut found = declared;
        found.extend(named.map(|(_, binding)| *binding));
        if !shadows {
            found.extend(
                bucket
                    .into_iter()
                    .flat_map(|b| &b.globs)
                    .filter(|(origin, _)| Some(*origin) != skip)
                    .map(|(_, binding)| *binding),
            );
        }
        found.retain(|binding| binding.audience.permits(world, from));
        found
    }

    pub(crate) fn lookup(
        &self,
        world: &World,
        module: ModuleId,
        name: &str,
        ty: bool,
        file: FileId,
    ) -> Lookup {
        let candidates = self.candidates(world, module, name, ty, file, None);
        select_binding(&candidates)
    }

    fn key_names<'s>(&'s self, world: &'s World, module: ModuleId) -> BTreeSet<&'s str> {
        let m = world.module(module);
        let mut keys: BTreeSet<_> = m
            .names
            .keys()
            .chain(m.children.keys())
            .map(String::as_str)
            .collect();
        if let Some(imports) = self.scopes.get(&module) {
            keys.extend(imports.keys().map(String::as_str));
        }
        if let Some(std) = world.std_module_name(module) {
            keys.extend(
                crate::names::BUILTIN
                    .iter()
                    .chain(crate::names::PLANNED)
                    .filter(|(_, owner, _)| *owner == std)
                    .map(|(name, _, _)| *name),
            );
        }
        keys
    }

    fn resolve_leaf(
        &self,
        world: &World,
        leaf: &Leaf<'_>,
        skip: Option<usize>,
        lexical: Option<&Lexical<'_>>,
        reads: &mut Vec<ModuleId>,
    ) -> Result<ResolvedLeaf, ImportError> {
        let mut result = ResolvedLeaf::default();
        let module_skip = if lexical.is_none() { skip } else { None };
        let here = leaf.module(world);
        let Some(first) = leaf.path.first().copied() else {
            return Err(ImportError::Missing(leaf.at.span()));
        };
        let first_name = leaf.text(world, first);
        let root = world.packages[world.module(here).package.0 as usize].root;
        let dependency = || {
            world
                .package_named_from(here, first_name)
                .map(|id| world.packages[id.0 as usize].root)
        };
        let mut segments = leaf.path.iter().copied().peekable();
        segments.next();
        let pub_module = |module| Binding {
            def: Def::Module(module),
            audience: Audience::Public,
        };
        let selecting_prefix = segments.peek().is_some() || leaf.glob;
        let mut current = if leaf.absolute {
            vec![pub_module(
                dependency().ok_or(ImportError::Missing(first.span()))?,
            )]
        } else {
            match first_name {
                "crate" => vec![pub_module(root)],
                "self" => vec![pub_module(here)],
                "super" => {
                    let mut module = world
                        .parent_module(here)
                        .ok_or(ImportError::Missing(first.span()))?;
                    while let Some(next) = segments.peek().copied()
                        && leaf.text(world, next) == "super"
                    {
                        result.uses.push(Use {
                            at: next.index(),
                            def: Def::Module(module),
                        });
                        module = world
                            .parent_module(module)
                            .ok_or(ImportError::Missing(next.span()))?;
                        segments.next();
                    }
                    vec![pub_module(module)]
                }
                _ => {
                    reads.push(here);
                    let in_scope = |ty| {
                        let local = lexical
                            .map(|l| l.candidates(first_name, ty, skip))
                            .unwrap_or_default();
                        if local.is_empty() {
                            self.candidates(world, here, first_name, ty, leaf.file, module_skip)
                        } else {
                            local
                        }
                    };
                    let mut found = in_scope(true);
                    if !selecting_prefix && !leaf.types_only {
                        found.extend(in_scope(false));
                    }
                    if found.is_empty()
                        && let Some(module) = dependency()
                    {
                        found.push(pub_module(module));
                    }
                    found
                }
            }
        };
        if current.is_empty() {
            return Err(ImportError::Missing(first.span()));
        }
        retain_unique_names(world, &current, first.span())?;
        result.uses.push(Use {
            at: first.index(),
            def: current[0].def,
        });
        let mut last = first;
        while let Some(segment) = segments.next() {
            let name = leaf.text(world, segment);
            let mut following = Vec::new();
            let types_only = segments.peek().is_some() || leaf.types_only || leaf.glob;
            match current[0].def {
                Def::Module(module) => {
                    reads.push(module);
                    following = self.candidates(world, module, name, true, leaf.file, module_skip);
                    if !types_only {
                        following.extend(self.candidates(
                            world,
                            module,
                            name,
                            false,
                            leaf.file,
                            module_skip,
                        ));
                    }
                }
                Def::Item(id) if world.item(id).kind == ItemKind::Enum && !types_only => {
                    if let Some(variant) = world.item(id).variants.iter().position(|v| v.0 == name)
                    {
                        following.extend(current.iter().map(|b| Binding {
                            def: Def::Variant(id, variant as u32),
                            audience: b.audience,
                        }));
                    }
                }
                _ => {}
            }
            if following.is_empty() {
                return Err(ImportError::Missing(segment.span()));
            }
            retain_unique_names(world, &following, segment.span())?;
            result.uses.push(Use {
                at: segment.index(),
                def: following[0].def,
            });
            last = segment;
            current = following;
        }
        if leaf.glob {
            let mut candidates = Vec::new();
            match current[0].def {
                Def::Module(source) => {
                    reads.push(source);
                    if source == here && lexical.is_none() {
                        return Err(ImportError::SelfGlob);
                    }
                    for name in self.key_names(world, source) {
                        for ty in [true, false] {
                            for binding in
                                self.candidates(world, source, name, ty, leaf.file, module_skip)
                            {
                                candidates.push((name, ty, binding));
                            }
                        }
                    }
                }
                Def::Item(id) if world.item(id).kind == ItemKind::Enum => {
                    for (variant, (name, _)) in world.item(id).variants.iter().enumerate() {
                        for binding in &current {
                            candidates.push((
                                name.as_str(),
                                false,
                                Binding {
                                    def: Def::Variant(id, variant as u32),
                                    audience: binding.audience,
                                },
                            ));
                        }
                    }
                }
                _ => return Err(ImportError::GlobTarget),
            }
            for (name, ty, binding) in candidates {
                if let Some(audience) = leaf.audience.intersection(world, binding.audience) {
                    let import = Imported {
                        name: name.into(),
                        ty,
                        binding: Binding {
                            audience,
                            ..binding
                        },
                    };
                    if !result.imports.contains(&import) {
                        result.imports.push(import);
                    }
                }
            }
        } else {
            let name = leaf.text(world, leaf.alias.unwrap_or(last));
            for ty in [true, false] {
                let mut selected = current
                    .iter()
                    .filter(|b| crate::resolve::in_namespace(world, b.def, ty));
                let Some(first) = selected.next() else {
                    continue;
                };
                if !first.audience.covers(world, leaf.audience)
                    && !selected.any(|b| b.audience.covers(world, leaf.audience))
                {
                    return Err(ImportError::Export(leaf.span()));
                }
                result.imports.push(Imported {
                    name: name.into(),
                    ty,
                    binding: Binding {
                        def: first.def,
                        audience: leaf.audience,
                    },
                });
            }
        }
        Ok(result)
    }
}

/// Emit one identity per namespace. Reaching the same declaration along two
/// visible paths can carry different audiences and does not make it ambiguous.
fn retain_unique_names(world: &World, bindings: &[Binding], span: Span) -> Result<(), ImportError> {
    let mut seen = [None, None];
    for binding in bindings {
        for ty in [false, true] {
            if !crate::resolve::in_namespace(world, binding.def, ty) {
                continue;
            }
            let slot = &mut seen[usize::from(ty)];
            if slot.is_some_and(|first| first != binding.def) {
                return Err(ImportError::Ambiguous(span));
            }
            *slot = Some(binding.def);
        }
    }
    Ok(())
}

impl ImportIndex {
    pub(crate) fn build(world: &World) -> (Self, Vec<crate::FileNames>) {
        let mut declarations = Vec::new();
        let mut files: Vec<_> = (0..world.files.len())
            .map(|_| crate::FileNames::default())
            .collect();
        for (i, file) in world.files.iter().enumerate() {
            if !world.organized_modules.contains_key(&file.module) {
                continue;
            }
            let id = FileId(i as u32);
            for item in file
                .parsed
                .tree
                .root()
                .children()
                .filter(|n| n.kind() == Kind::UseItem && !n.has_error())
            {
                if let Some(tree) = item.child(Kind::UseTree) {
                    let visibility = world.visibility_of(id, item);
                    let audience = Audience::declared(world, file.module, id, visibility);
                    leaves(tree, &[], false, id, audience, &mut declarations);
                }
            }
        }

        let mut index = Self::default();
        let mut previous = vec![Vec::new(); declarations.len()];
        let mut watchers = vec![BTreeSet::new(); world.modules.len()];
        let mut dirty: Vec<_> = (0..declarations.len()).collect();
        // Read from the previous round's index and apply changes together.
        // A name introduced into one module wakes only readers of that module.
        // Start with declarations only, so empty cycles cannot invent a name.
        for _ in 0..=declarations.len().saturating_mul(2) {
            if dirty.is_empty() {
                break;
            }
            let mut changes = Vec::new();
            for origin in dirty.drain(..) {
                let mut reads = Vec::new();
                let proposals = index
                    .resolve_leaf(world, &declarations[origin], Some(origin), None, &mut reads)
                    .map_or_else(|_| Vec::new(), |ok| ok.imports);
                for source in reads {
                    watchers[source.0 as usize].insert(origin);
                }
                if proposals != previous[origin] {
                    changes.push((origin, proposals));
                }
            }
            let mut affected = BTreeSet::new();
            for (origin, proposals) in changes {
                let leaf = &declarations[origin];
                let scope = leaf.module(world);
                replace_bindings(
                    index.scopes.entry(scope).or_default(),
                    origin,
                    leaf.glob,
                    &previous[origin],
                    &proposals,
                );
                previous[origin] = proposals;
                affected.extend(watchers[scope.0 as usize].iter().copied());
            }
            dirty.extend(affected);
        }

        for (origin, leaf) in declarations.iter().enumerate() {
            let output = &mut files[leaf.file.0 as usize];
            let result = index.resolve_leaf(world, leaf, Some(origin), None, &mut Vec::new());
            if result.as_ref().map_or(!previous[origin].is_empty(), |ok| {
                ok.imports != previous[origin]
            }) {
                // A binding that introduces a shadow of its own target
                // may oscillate instead of specifying any declaration.
                output.diags.push(unstable_import(leaf.span()));
                continue;
            }
            match result {
                Ok(result) => {
                    output.uses.extend(result.uses);
                    index.report_collisions(
                        world,
                        leaf,
                        origin,
                        &result.imports,
                        &mut output.diags,
                    );
                }
                Err(error) => output.diags.push(error.diagnostic(world, leaf)),
            }
        }
        index.public_exports(world, &declarations, &mut files);
        index.collect_method_traits(world);
        (index, files)
    }

    fn report_collisions(
        &self,
        world: &World,
        leaf: &Leaf<'_>,
        origin: usize,
        imports: &[Imported],
        diags: &mut Vec<Diagnostic>,
    ) {
        if leaf.glob {
            return;
        }
        let module = leaf.module(world);
        for import in imports.iter().filter(|import| import.name != "_") {
            let Some(bucket) = self
                .scopes
                .get(&module)
                .and_then(|names| names.get(&import.name))
                .map(|entry| &entry[usize::from(import.ty)])
            else {
                continue;
            };
            if bucket.named.iter().any(|(other, _)| *other < origin)
                || !direct(world, module, &import.name, import.ty).is_empty()
            {
                diags.push(
                    Diagnostic::new(
                        codes::IMPORT_CLASH,
                        format!("`{}` is already a name in this module", import.name),
                        leaf.span(),
                        "a second binding in this namespace",
                    )
                    .help("Choose a different import alias or use the item through its module."),
                );
                return;
            }
        }
    }

    fn collect_method_traits(&mut self, world: &World) {
        for (&module, names) in &self.scopes {
            let Some(&file) = world.module(module).files.first() else {
                continue;
            };
            let traits = names
                .keys()
                .flat_map(|name| self.candidates(world, module, name, true, file, None))
                .filter_map(|binding| trait_id(world, binding.def))
                .collect();
            self.method_traits.insert(module, traits);
        }
    }

    fn public_exports(
        &mut self,
        world: &World,
        declarations: &[Leaf<'_>],
        files: &mut [crate::FileNames],
    ) {
        let mut pending = Vec::new();
        for crate_ in &world.packages {
            if world.organized_modules.contains_key(&crate_.root) {
                pending.push(crate_.root);
            }
        }
        let mut reported = HashSet::new();
        while let Some(module) = pending.pop() {
            if !self.public_modules.insert(module) {
                continue;
            }
            let m = world.module(module);
            pending.extend(
                m.children
                    .values()
                    .copied()
                    .filter(|child| world.organized_modules.get(child) == Some(&Vis::Public)),
            );
            let Some(names) = self.scopes.get(&module) else {
                continue;
            };
            for (name, buckets) in names {
                for (ty, bucket) in buckets.iter().enumerate() {
                    let shadows = name != "_"
                        && (!bucket.named.is_empty()
                            || !direct(world, module, name, ty == 1).is_empty());
                    for (origin, binding) in bucket
                        .named
                        .iter()
                        .chain(bucket.globs.iter().filter(|_| !shadows))
                        .filter(|(_, binding)| binding.audience == Audience::Public)
                    {
                        // A public anonymous trait import still enables method
                        // lookup for a downstream glob importer.
                        let export = if name == "_" {
                            let Some(trait_id) = trait_id(world, binding.def) else {
                                continue;
                            };
                            &world.item(trait_id).name
                        } else {
                            name
                        };
                        let (owned_by, item) = match binding.def {
                            Def::Item(id) | Def::Variant(id, _) => {
                                (world.item(id).module, Some(id))
                            }
                            Def::Module(imported) => (imported, None),
                            _ => continue,
                        };
                        let from = m.package;
                        let to = world.module(owned_by).package;
                        if world
                            .crate_edges
                            .get(from.0 as usize)
                            .is_some_and(|edge| edge.library)
                            && !world.public_path(from, to)
                            && reported.insert((*origin, to))
                        {
                            let leaf = &declarations[*origin];
                            files[leaf.file.0 as usize].diags.push(
                                crate::exposure::exposure_error(
                                    world,
                                    from,
                                    to,
                                    leaf.span(),
                                    format!("re-export of `{export}` exposes a private dependency"),
                                ),
                            );
                        }
                        if from == to {
                            if let Some(id) = item {
                                self.public_items.insert(id);
                            } else {
                                pending.push(owned_by);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn replace_bindings(
    scope: &mut Names,
    origin: usize,
    glob: bool,
    previous: &[Imported],
    next: &[Imported],
) {
    for import in previous {
        let bucket =
            &mut scope.get_mut(&import.name).expect("registered binding")[usize::from(import.ty)];
        bucket.entries(glob).retain(|(id, _)| *id != origin);
    }
    for import in next {
        let bucket = &mut scope.entry(import.name.clone()).or_default()[usize::from(import.ty)];
        let entries = bucket.entries(glob);
        let position = entries.partition_point(|(id, _)| *id <= origin);
        entries.insert(position, (origin, import.binding));
    }
}

impl BlockImports {
    pub(crate) fn lookup(&self, name: &str, ty: bool) -> Lookup {
        select_binding(&block_candidates(&self.names, name, ty, None))
    }

    pub(crate) fn method_traits(
        &self,
        world: &World,
        nested: &[(&str, crate::Local)],
    ) -> HashSet<ItemId> {
        self.names
            .keys()
            .filter(|name| {
                !nested
                    .iter()
                    .any(|(declared, local)| local.type_namespace && *declared == name.as_str())
            })
            .flat_map(|name| block_candidates(&self.names, name, true, None))
            .filter_map(|binding| trait_id(world, binding.def))
            .collect()
    }

    pub(crate) fn resolve(
        world: &World,
        file: FileId,
        block: Node<'_>,
        locals_start: usize,
        nested: &[(&str, crate::Local)],
        outer: &[Self],
    ) -> (Self, crate::FileNames) {
        let mut scope = Self {
            locals_start,
            names: Names::new(),
        };
        let mut output = crate::FileNames::default();
        let mut declarations = Vec::new();
        let module = world.file(file).module;
        for item in block
            .children()
            .filter(|n| n.kind() == Kind::UseItem && !n.has_error())
        {
            if let Some(tree) = item.child(Kind::UseTree) {
                let audience =
                    Audience::declared(world, module, file, world.visibility_of(file, item));
                leaves(tree, &[], false, file, audience, &mut declarations);
            }
        }
        let mut previous = vec![Vec::new(); declarations.len()];
        let resolve = |names: &Names, origin| {
            let lexical = Lexical {
                current: names,
                outer,
            };
            world.imports.resolve_leaf(
                world,
                &declarations[origin],
                Some(origin),
                Some(&lexical),
                &mut Vec::new(),
            )
        };
        for _ in 0..=declarations.len().saturating_mul(2) {
            let next: Vec<_> = (0..declarations.len())
                .map(|origin| {
                    resolve(&scope.names, origin).map_or_else(|_| Vec::new(), |ok| ok.imports)
                })
                .collect();
            if next == previous {
                break;
            }
            for (origin, leaf) in declarations.iter().enumerate() {
                if next[origin] != previous[origin] {
                    replace_bindings(
                        &mut scope.names,
                        origin,
                        leaf.glob,
                        &previous[origin],
                        &next[origin],
                    );
                }
            }
            previous = next;
        }
        for (origin, leaf) in declarations.iter().enumerate() {
            let result = match resolve(&scope.names, origin) {
                Ok(result) if result.imports == previous[origin] => result,
                Err(err) if previous[origin].is_empty() => {
                    output.diags.push(err.diagnostic(world, leaf));
                    continue;
                }
                _ => {
                    output.diags.push(unstable_import(leaf.span()));
                    continue;
                }
            };
            output.uses.extend(result.uses);
            if !leaf.glob
                && let Some(import) = result.imports.iter().filter(|i| i.name != "_").find(|i| {
                    nested
                        .iter()
                        .any(|(name, local)| *name == i.name && local.type_namespace == i.ty)
                        || scope.names[&i.name][usize::from(i.ty)]
                            .named
                            .iter()
                            .any(|(other, _)| *other < origin)
                })
            {
                output.diags.push(
                    Diagnostic::new(
                        codes::IMPORT_CLASH,
                        format!("`{}` is already a name in this block", import.name),
                        leaf.span(),
                        "a second binding in this namespace",
                    )
                    .help("Choose a different import alias or use the item through its module."),
                );
            }
        }
        (scope, output)
    }
}

fn trait_id(world: &World, def: Def) -> Option<ItemId> {
    match def {
        Def::Item(id) if world.item(id).kind == ItemKind::Interface => Some(id),
        _ => None,
    }
}

fn unstable_import(span: Span) -> Diagnostic {
    Diagnostic::new(
        codes::BAD_IMPORT,
        "these imports change which paths they select",
        span,
        "no stable resolution for this import",
    )
    .help("Use an explicit crate or dependency anchor to select the intended target.")
}

impl ImportError {
    fn diagnostic(self, world: &World, leaf: &Leaf<'_>) -> Diagnostic {
        let source = &world.file(leaf.file).text;
        match self {
            Self::Missing(span) => Diagnostic::new(
                codes::BAD_IMPORT,
                format!(
                    "cannot resolve `{}` in this import",
                    &source[span.start as usize..span.end as usize]
                ),
                span,
                "no accessible binding for this path segment",
            )
            .help("Check the path and the visibility of its declarations."),
            Self::Ambiguous(span) => Diagnostic::new(
                codes::BAD_IMPORT,
                format!(
                    "`{}` is ambiguous in this import",
                    &source[span.start as usize..span.end as usize]
                ),
                span,
                "more than one declaration has this name",
            )
            .help("Import from the module that declares the item."),
            Self::Export(span) => Diagnostic::new(
                codes::NOT_VISIBLE,
                "this re-export would widen the visibility of its target",
                span,
                "the selected binding has a smaller audience",
            )
            .help("Narrow the re-export or make the target visible to the requested audience."),
            Self::GlobTarget => Diagnostic::new(
                codes::BAD_IMPORT,
                "a glob imports a module's bindings or an enum's variants",
                leaf.at.span(),
                "this target has neither kind of contents",
            ),
            Self::SelfGlob => Diagnostic::new(
                codes::BAD_IMPORT,
                "a module cannot import itself with a glob",
                leaf.at.span(),
                "this path resolves to the importing module",
            ),
        }
    }
}
