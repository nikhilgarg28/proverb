//! Import bindings for explicit modules, resolved before item bodies.

use crate::{Def, FileId, ItemId, ItemKind, ModuleId, Use, Vis, World, codes};
use proverb_syntax::hash::FastMap;
use proverb_syntax::{Diagnostic, Kind, Node, Span};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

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
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Binding {
    def: Def,
    audience: Audience,
}

#[derive(Clone, PartialEq, Eq)]
struct Imported<'s> {
    name: &'s str,
    ty: bool,
    binding: Binding,
}

struct Leaf<'s> {
    file: FileId,
    path: Path<'s>,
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

/// The segments of a leaf's path, held inline when there are few, as
/// there nearly always are.
#[derive(Clone)]
enum Path<'s> {
    Inline([Node<'s>; 4], u8),
    Heap(Vec<Node<'s>>),
}

impl<'s> Path<'s> {
    /// An empty path; `filler` only fills the unused slots.
    fn new(filler: Node<'s>) -> Self {
        Self::Inline([filler; 4], 0)
    }

    fn push(&mut self, node: Node<'s>) {
        match self {
            Self::Inline(nodes, len) if (*len as usize) < nodes.len() => {
                nodes[*len as usize] = node;
                *len += 1;
            }
            Self::Inline(nodes, _) => {
                let mut heap = nodes.to_vec();
                heap.push(node);
                *self = Self::Heap(heap);
            }
            Self::Heap(nodes) => nodes.push(node),
        }
    }

    fn pop(&mut self) {
        match self {
            Self::Inline(_, len) => *len = len.saturating_sub(1),
            Self::Heap(nodes) => {
                nodes.pop();
            }
        }
    }
}

impl<'s> std::ops::Deref for Path<'s> {
    type Target = [Node<'s>];

    fn deref(&self) -> &[Node<'s>] {
        match self {
            Self::Inline(nodes, len) => &nodes[..*len as usize],
            Self::Heap(nodes) => nodes,
        }
    }
}

fn leaves<'s>(
    tree: Node<'s>,
    prefix: &Path<'s>,
    parent_absolute: bool,
    file: FileId,
    audience: Audience,
    out: &mut Vec<Leaf<'s>>,
) {
    let mut path = prefix.clone();
    let (mut group, mut star, mut alias, mut after_as) = (None, false, None, false);
    let mut absolute = parent_absolute;
    for (i, n) in tree.children().enumerate() {
        match n.kind() {
            Kind::ColonColon if i == 0 => absolute = true,
            Kind::As => after_as = true,
            Kind::Ident | Kind::SelfLower | Kind::Underscore if after_as => {
                alias = alias.or(Some(n));
            }
            Kind::Ident | Kind::SelfLower => path.push(n),
            Kind::ImportList => group = Some(n),
            Kind::Star => star = true,
            _ => {}
        }
    }
    if let Some(group) = group {
        for entry in group.children().filter(|n| n.kind() == Kind::UseTree) {
            leaves(entry, &path, absolute, file, audience, out);
        }
        return;
    }
    // `a::{self}` imports `a` itself, in the type namespace
    let types_only = !prefix.is_empty()
        && !star
        && path.len() == prefix.len() + 1
        && path[prefix.len()].kind() == Kind::SelfLower;
    if types_only {
        path.pop();
    }
    out.push(Leaf {
        file,
        path,
        alias,
        at: tree,
        absolute,
        types_only,
        glob: star,
        audience,
    });
}

/// What the leaves binding one name in one namespace bind, by leaf, held
/// inline when there is one, as there nearly always is.
#[derive(Default)]
enum Bucket {
    #[default]
    Empty,
    One([(usize, Binding); 1]),
    Many(Vec<(usize, Binding)>),
}

impl Bucket {
    /// Add what `origin` binds, in the order of the leaves.
    fn insert(&mut self, origin: usize, binding: Binding) {
        match self {
            Self::Empty => *self = Self::One([(origin, binding)]),
            Self::One([first]) => {
                let mut many = vec![*first];
                let at = usize::from(first.0 <= origin);
                many.insert(at, (origin, binding));
                *self = Self::Many(many);
            }
            Self::Many(named) => {
                let at = named.partition_point(|(id, _)| *id <= origin);
                named.insert(at, (origin, binding));
            }
        }
    }
}

impl std::ops::Deref for Bucket {
    type Target = [(usize, Binding)];

    fn deref(&self) -> &[(usize, Binding)] {
        match self {
            Self::Empty => &[],
            Self::One(one) => one,
            Self::Many(named) => named,
        }
    }
}

type Names = FastMap<String, [Bucket; 2]>;

/// A glob import, `use a::b::*;`: always an error (`mod.use.glob`). It
/// binds nothing; what its path names is kept so that the error can offer
/// the named import of what the module uses from there.
pub(crate) struct Glob {
    pub(crate) file: FileId,
    pub(crate) module: ModuleId,
    pub(crate) star: Span,
    /// the path before `*`, as written
    pub(crate) path: String,
    /// what the path names, when it names a module or an enum
    pub(crate) target: Option<Def>,
    /// whether that module or enum is already a name of the glob's
    /// module: a child module, or an enum it declares
    pub(crate) in_scope: bool,
}

#[derive(Default)]
pub(crate) struct ImportIndex {
    /// what each module's imports bind, by module
    scopes: Vec<Names>,
    /// the module-level globs, each an error once the names its module
    /// uses are known
    pub(crate) globs: Vec<Glob>,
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
    /// Append what `name` names in the nearest block scope binding it.
    fn candidates(
        &self,
        name: &str,
        ty: bool,
        origin: Option<usize>,
        demand: Option<&Demand<'_>>,
        out: &mut Vec<Binding>,
    ) {
        if let Some(demand) = demand {
            demand.read(None, name, origin);
        }
        let start = out.len();
        block_candidates(self.current, name, ty, origin, out);
        for scope in self.outer.iter().rev() {
            if out.len() != start {
                return;
            }
            block_candidates(&scope.names, name, ty, None, out);
        }
    }
}

fn block_candidates(
    names: &Names,
    name: &str,
    ty: bool,
    skip: Option<usize>,
    out: &mut Vec<Binding>,
) {
    let Some(buckets) = names.get(name) else {
        return;
    };
    out.extend(
        buckets[usize::from(ty)]
            .iter()
            .filter(|(id, _)| Some(*id) != skip)
            .map(|(_, binding)| *binding),
    );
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
}

type Imports<'s> = [Option<Imported<'s>>; 2];

/// The buffers a leaf is resolved in, kept between leaves.
#[derive(Default)]
struct Scratch {
    /// what the path names so far
    current: Vec<Binding>,
    /// what its next segment names
    following: Vec<Binding>,
}

struct ResolvedLeaf<'s> {
    /// what it binds, by namespace (value, type)
    imports: Imports<'s>,
    uses: Vec<Use>,
    /// of a glob: what its path names
    target: Option<Def>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Waiting,
    Resolving,
    Done,
}

/// The leaves of one scope while they are resolved, each once, without
/// rounds: a leaf that reads a name another leaf binds waits until that
/// leaf is resolved. Without globs, the name a leaf binds is written in
/// it, so whom a read waits for is known before anything is resolved. A
/// leaf being resolved further up the chain is a cycle of named imports
/// with nothing behind it, and binds nothing to the leaves in it.
struct Demand<'s> {
    /// the first leaf that binds each name, by the module that holds it
    /// (the last entry: a block's own scope)
    binders: Vec<FastMap<&'s str, usize>>,
    /// the next leaf binding the same name in the same scope
    next: Vec<Option<usize>>,
    /// the leaves are a block's
    block: bool,
    state: RefCell<Vec<State>>,
    /// what the last attempt read that is still waiting
    blocked: RefCell<Option<usize>>,
}

impl<'s> Demand<'s> {
    fn new(leaves: &[Leaf<'s>], world: &'s World, block: bool) -> Self {
        let mut binders: Vec<FastMap<&'s str, usize>> = Vec::new();
        binders.resize_with(
            if block { 1 } else { world.modules.len() },
            FastMap::default,
        );
        let scope_of = |leaf: &Leaf<'_>| {
            if block {
                0
            } else {
                leaf.module(world).0 as usize
            }
        };
        let mut counts = vec![0; binders.len()];
        for leaf in leaves {
            counts[scope_of(leaf)] += 1;
        }
        for (names, count) in binders.iter_mut().zip(counts) {
            names.reserve(count);
        }
        let mut next = vec![None; leaves.len()];
        // in reverse, so that each chain runs in the order of the leaves
        for (origin, leaf) in leaves.iter().enumerate().rev() {
            if leaf.glob {
                continue;
            }
            let Some(name) = leaf.alias.or_else(|| leaf.path.last().copied()) else {
                continue;
            };
            if let Some(after) = binders[scope_of(leaf)].insert(leaf.text(world, name), origin) {
                next[origin] = Some(after);
            }
        }
        Self {
            binders,
            next,
            block,
            state: RefCell::new(vec![State::Waiting; leaves.len()]),
            blocked: RefCell::new(None),
        }
    }

    /// A read of `name` in `scope`: the first leaf binding it that is
    /// still waiting must be resolved first.
    fn read(&self, scope: Option<ModuleId>, name: &str, skip: Option<usize>) {
        let mut blocked = self.blocked.borrow_mut();
        if blocked.is_some() {
            return;
        }
        // a block's leaves bind in its own scope, a module's in their module
        let index = match (scope, self.block) {
            (None, true) => 0,
            (Some(m), false) => m.0 as usize,
            _ => return,
        };
        let Some(&first) = self.binders.get(index).and_then(|names| names.get(name)) else {
            return;
        };
        let state = self.state.borrow();
        *blocked = std::iter::successors(Some(first), |&o| self.next[o])
            .find(|&o| Some(o) != skip && state[o] == State::Waiting);
    }

    /// Resolve every leaf once, each after the leaves its reads wait for:
    /// `attempt` resolves a leaf against `scope`, `commit` binds what it
    /// found there.
    fn settle<S>(
        &self,
        scope: &mut S,
        mut attempt: impl FnMut(&S, usize, &Demand<'s>) -> Result<ResolvedLeaf<'s>, ImportError>,
        mut commit: impl FnMut(&mut S, usize, &Imports<'s>),
    ) -> Vec<Option<Result<ResolvedLeaf<'s>, ImportError>>> {
        let n = self.state.borrow().len();
        let mut results: Vec<Option<Result<ResolvedLeaf<'s>, ImportError>>> =
            (0..n).map(|_| None).collect();
        for root in 0..n {
            if self.state.borrow()[root] != State::Waiting {
                continue;
            }
            self.state.borrow_mut()[root] = State::Resolving;
            let mut stack = vec![root];
            while let Some(&top) = stack.last() {
                *self.blocked.borrow_mut() = None;
                let result = attempt(scope, top, self);
                if let Some(first) = self.blocked.borrow_mut().take() {
                    self.state.borrow_mut()[first] = State::Resolving;
                    stack.push(first);
                    continue;
                }
                if let Ok(found) = &result {
                    commit(scope, top, &found.imports);
                }
                self.state.borrow_mut()[top] = State::Done;
                results[top] = Some(result);
                stack.pop();
            }
        }
        results
    }
}

/// Whether `module` itself binds `name` in one namespace.
fn binds_directly(world: &World, module: ModuleId, name: &str, ty: bool) -> bool {
    let mut any = false;
    each_direct(world, module, name, ty, |_| any = true);
    any
}

/// What `module` itself binds to `name` in one namespace: its declarations
/// and child modules, else what the standard library declares by rule.
fn each_direct(world: &World, module: ModuleId, name: &str, ty: bool, found: impl FnMut(Binding)) {
    Direct::of(world, module, name).each(world, ty, found);
}

/// What a module declares under one name, looked up once for both
/// namespaces.
struct Direct<'w> {
    module: ModuleId,
    name: &'w str,
    items: &'w [ItemId],
    child: Option<ModuleId>,
}

impl<'w> Direct<'w> {
    fn of(world: &'w World, module: ModuleId, name: &'w str) -> Self {
        let m = world.module(module);
        Self {
            module,
            name,
            items: m.names.get(name).map_or(&[], |ids| ids.as_slice()),
            child: m.children.get(name).copied(),
        }
    }

    fn each(&self, world: &World, ty: bool, mut found: impl FnMut(Binding)) {
        let mut any = false;
        for &id in self.items {
            if crate::resolve::in_namespace(world, Def::Item(id), ty) {
                let item = world.item(id);
                any = true;
                found(Binding {
                    def: Def::Item(id),
                    audience: Audience::declared(world, self.module, item.file, item.vis),
                });
            }
        }
        if ty && let Some(child) = self.child {
            let audience = world
                .organized_modules
                .get(&child)
                .map_or(Audience::Public, |&vis| {
                    Audience::declared(world, self.module, world.module(self.module).files[0], vis)
                });
            any = true;
            found(Binding {
                def: Def::Module(child),
                audience,
            });
        }
        if !any
            && let Some(def) = world.std_by_rule(self.module, self.name)
            && crate::resolve::in_namespace(world, def, ty)
        {
            found(Binding {
                def,
                audience: Audience::Public,
            });
        }
    }
}

impl ImportIndex {
    #[allow(clippy::too_many_arguments)]
    fn candidates(
        &self,
        world: &World,
        module: ModuleId,
        name: &str,
        namespaces: &[bool],
        from: FileId,
        skip: Option<usize>,
        demand: Option<&Demand<'_>>,
        out: &mut Vec<Binding>,
    ) {
        if let Some(demand) = demand {
            demand.read(Some(module), name, skip);
        }
        let mut see = |binding: Binding| {
            if binding.audience.permits(world, from) {
                out.push(binding);
            }
        };
        let direct = Direct::of(world, module, name);
        let imported = self.names(module).and_then(|names| names.get(name));
        for &ty in namespaces {
            direct.each(world, ty, &mut see);
            for (_, binding) in imported
                .into_iter()
                .flat_map(|b| b[usize::from(ty)].iter())
                .filter(|(origin, _)| Some(*origin) != skip)
            {
                see(*binding);
            }
        }
    }

    /// What `module`'s imports bind.
    fn names(&self, module: ModuleId) -> Option<&Names> {
        self.scopes.get(module.0 as usize)
    }

    pub(crate) fn lookup(
        &self,
        world: &World,
        module: ModuleId,
        name: &str,
        ty: bool,
        file: FileId,
    ) -> Lookup {
        // `select_binding` over `candidates`, with nothing collected
        let mut first = None;
        let mut ambiguous = false;
        let mut see = |b: Binding| {
            if !b.audience.permits(world, file) {
                return;
            }
            match first {
                None => first = Some(b.def),
                Some(d) if d != b.def => ambiguous = true,
                Some(_) => {}
            }
        };
        each_direct(world, module, name, ty, &mut see);
        for (_, binding) in self
            .names(module)
            .and_then(|names| names.get(name))
            .into_iter()
            .flat_map(|b| b[usize::from(ty)].iter())
        {
            see(*binding);
        }
        match first {
            None => Lookup::Missing,
            Some(_) if ambiguous => Lookup::Ambiguous,
            Some(def) => Lookup::Found(def),
        }
    }

    /// Whether `name` is accessible from `file` in what a glob's path
    /// names: a module's bindings or an enum's variants.
    pub(crate) fn in_target(&self, world: &World, target: Def, name: &str, file: FileId) -> bool {
        match target {
            Def::Module(source) => [true, false]
                .into_iter()
                .any(|ty| self.lookup(world, source, name, ty, file) != Lookup::Missing),
            Def::Item(id) => world.item(id).variants.iter().any(|(v, _)| v == name),
            _ => false,
        }
    }

    fn resolve_leaf<'s>(
        &self,
        world: &'s World,
        leaf: &Leaf<'s>,
        skip: Option<usize>,
        lexical: Option<&Lexical<'_>>,
        demand: Option<&Demand<'_>>,
        scratch: &mut Scratch,
    ) -> Result<ResolvedLeaf<'s>, ImportError> {
        let mut result = ResolvedLeaf {
            imports: [None, None],
            uses: Vec::with_capacity(leaf.path.len()),
            target: None,
        };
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
        let Scratch { current, following } = scratch;
        current.clear();
        if leaf.absolute {
            current.push(pub_module(
                dependency().ok_or(ImportError::Missing(first.span()))?,
            ));
        } else {
            match first_name {
                "crate" => current.push(pub_module(root)),
                "self" => current.push(pub_module(here)),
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
                    current.push(pub_module(module));
                }
                _ => {
                    let in_scope = |ty, out: &mut Vec<Binding>| {
                        let start = out.len();
                        if let Some(lexical) = lexical {
                            lexical.candidates(first_name, ty, skip, demand, out);
                        }
                        if out.len() == start {
                            self.candidates(
                                world,
                                here,
                                first_name,
                                &[ty],
                                leaf.file,
                                module_skip,
                                demand,
                                out,
                            );
                        }
                    };
                    in_scope(true, current);
                    if !selecting_prefix && !leaf.types_only {
                        in_scope(false, current);
                    }
                    if current.is_empty()
                        && let Some(module) = dependency()
                    {
                        current.push(pub_module(module));
                    }
                }
            }
        }
        if current.is_empty() {
            return Err(ImportError::Missing(first.span()));
        }
        retain_unique_names(world, current, first.span())?;
        result.uses.push(Use {
            at: first.index(),
            def: current[0].def,
        });
        let mut last = first;
        while let Some(segment) = segments.next() {
            let name = leaf.text(world, segment);
            following.clear();
            let types_only = segments.peek().is_some() || leaf.types_only || leaf.glob;
            match current[0].def {
                Def::Module(module) => self.candidates(
                    world,
                    module,
                    name,
                    if types_only { &[true] } else { &[true, false] },
                    leaf.file,
                    module_skip,
                    demand,
                    following,
                ),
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
            retain_unique_names(world, following, segment.span())?;
            result.uses.push(Use {
                at: segment.index(),
                def: following[0].def,
            });
            last = segment;
            std::mem::swap(current, following);
        }
        if leaf.glob {
            // a glob binds nothing; its error names what its path names
            result.target = match current[0].def {
                def @ Def::Module(_) => Some(def),
                def @ Def::Item(id) if world.item(id).kind == ItemKind::Enum => Some(def),
                _ => None,
            };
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
                result.imports[usize::from(ty)] = Some(Imported {
                    name,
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
    if let [_] = bindings {
        return Ok(());
    }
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
                    leaves(
                        tree,
                        &Path::new(tree),
                        false,
                        id,
                        audience,
                        &mut declarations,
                    );
                }
            }
        }

        // Each named import is resolved once, by following its path, after
        // the imports that bind the names its path reads (no rounds).
        let mut index = Self::default();
        index
            .scopes
            .resize_with(world.modules.len(), Names::default);
        // at most one name per leaf, so that binding never rehashes
        let mut counts = vec![0; world.modules.len()];
        for leaf in &declarations {
            counts[leaf.module(world).0 as usize] += 1;
        }
        for (names, count) in index.scopes.iter_mut().zip(counts) {
            names.reserve(count);
        }
        let demand = Demand::new(&declarations, world, false);
        let mut scratch = Scratch::default();
        let results = demand.settle(
            &mut index,
            |index, origin, demand| {
                index.resolve_leaf(
                    world,
                    &declarations[origin],
                    Some(origin),
                    None,
                    Some(demand),
                    &mut scratch,
                )
            },
            |index, origin, imports| {
                let leaf = &declarations[origin];
                bind(
                    &mut index.scopes[leaf.module(world).0 as usize],
                    origin,
                    imports,
                );
            },
        );

        for ((origin, leaf), result) in declarations.iter().enumerate().zip(results) {
            let output = &mut files[leaf.file.0 as usize];
            match result.expect("every leaf is resolved") {
                Ok(result) => {
                    output.uses.extend(result.uses);
                    if leaf.glob {
                        index.globs.push(glob(world, leaf, result.target));
                    } else {
                        index.report_collisions(
                            world,
                            leaf,
                            origin,
                            &result.imports,
                            &mut output.diags,
                        );
                    }
                }
                Err(error) => {
                    output.diags.push(error.diagnostic(world, leaf));
                    if leaf.glob {
                        index.globs.push(glob(world, leaf, None));
                    }
                }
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
        imports: &Imports<'_>,
        diags: &mut Vec<Diagnostic>,
    ) {
        let module = leaf.module(world);
        for import in imports.iter().flatten().filter(|import| import.name != "_") {
            let Some(bucket) = self
                .names(module)
                .and_then(|names| names.get(import.name))
                .map(|entry| &entry[usize::from(import.ty)])
            else {
                continue;
            };
            if bucket.iter().any(|(other, _)| *other < origin)
                || binds_directly(world, module, import.name, import.ty)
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
        for (module, names) in self.scopes.iter().enumerate() {
            if names.is_empty() {
                continue;
            }
            let module = ModuleId(module as u32);
            let Some(&file) = world.module(module).files.first() else {
                continue;
            };
            // the traits the module's imports bind; a declared trait of the
            // same name would be a clash
            let traits = names
                .values()
                .flat_map(|buckets| buckets[1].iter())
                .filter(|(_, binding)| binding.audience.permits(world, file))
                .filter_map(|(_, binding)| trait_id(world, binding.def))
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
            let Some(names) = self.scopes.get(module.0 as usize) else {
                continue;
            };
            // in the order of the names, so that what is reported is too
            let mut sorted: Vec<_> = names.iter().collect();
            sorted.sort_unstable_by(|a, b| a.0.cmp(b.0));
            for (name, buckets) in sorted {
                for bucket in buckets {
                    for (origin, binding) in bucket
                        .iter()
                        .filter(|(_, binding)| binding.audience == Audience::Public)
                    {
                        // A public anonymous trait import still enables method
                        // lookup for a downstream importer.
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

/// Bind what a leaf imports in its scope, in the order of the leaves.
fn bind(scope: &mut Names, origin: usize, imports: &Imports<'_>) {
    for import in imports.iter().flatten() {
        let buckets = match scope.get_mut(import.name) {
            Some(buckets) => buckets,
            None => scope.entry(import.name.to_owned()).or_default(),
        };
        let bucket = &mut buckets[usize::from(import.ty)];
        bucket.insert(origin, import.binding);
    }
}

/// A glob's record, from its leaf.
fn glob(world: &World, leaf: &Leaf<'_>, target: Option<Def>) -> Glob {
    let path = leaf
        .path
        .iter()
        .map(|n| leaf.text(world, *n))
        .collect::<Vec<_>>()
        .join("::");
    let module = leaf.module(world);
    let in_scope = match target {
        Some(Def::Module(m)) => world.parent_module(m) == Some(module),
        Some(Def::Item(id)) => world.item(id).module == module,
        _ => false,
    };
    Glob {
        file: leaf.file,
        module,
        in_scope,
        star: leaf
            .at
            .child(Kind::Star)
            .map_or(leaf.at.span(), |s| s.span()),
        path: if leaf.absolute {
            format!("::{path}")
        } else {
            path
        },
        target,
    }
}

impl BlockImports {
    pub(crate) fn lookup(&self, name: &str, ty: bool) -> Lookup {
        let mut found = Vec::new();
        block_candidates(&self.names, name, ty, None, &mut found);
        select_binding(&found)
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
            .flat_map(|name| {
                let mut found = Vec::new();
                block_candidates(&self.names, name, true, None, &mut found);
                found
            })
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
            names: Names::default(),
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
                leaves(
                    tree,
                    &Path::new(tree),
                    false,
                    file,
                    audience,
                    &mut declarations,
                );
            }
        }
        if declarations.is_empty() {
            return (scope, output);
        }
        let demand = Demand::new(&declarations, world, true);
        let mut scratch = Scratch::default();
        let results = demand.settle(
            &mut scope.names,
            |names, origin, demand| {
                let lexical = Lexical {
                    current: names,
                    outer,
                };
                world.imports.resolve_leaf(
                    world,
                    &declarations[origin],
                    Some(origin),
                    Some(&lexical),
                    Some(demand),
                    &mut scratch,
                )
            },
            bind,
        );
        for ((origin, leaf), result) in declarations.iter().enumerate().zip(results) {
            let result = match result.expect("every leaf is resolved") {
                Ok(result) => result,
                Err(err) => {
                    output.diags.push(err.diagnostic(world, leaf));
                    if leaf.glob {
                        output.diags.push(glob(world, leaf, None).error(&[]));
                    }
                    continue;
                }
            };
            output.uses.extend(result.uses);
            if leaf.glob {
                output
                    .diags
                    .push(glob(world, leaf, result.target).error(&[]));
            } else if let Some(import) = result
                .imports
                .iter()
                .flatten()
                .filter(|i| i.name != "_")
                .find(|i| {
                    nested
                        .iter()
                        .any(|(name, local)| *name == i.name && local.type_namespace == i.ty)
                        || scope.names[i.name][usize::from(i.ty)]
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
        }
    }
}

impl Glob {
    /// The error of a glob (`mod.use.glob`), with the named import of
    /// `used`, the names its module uses from what the path names.
    pub(crate) fn error(&self, used: &[&str]) -> Diagnostic {
        let path = &self.path;
        let d = Diagnostic::new(
            codes::GLOB_IMPORT,
            "glob imports are not supported",
            self.star,
            "every imported name is written out",
        );
        let d = match used {
            [] => d.help(format!(
                "write each name this module uses from `{path}`: `use {path}::{{..}};`"
            )),
            [one] => d.fix(
                format!("this module uses `{one}` from `{path}`: `use {path}::{one};`"),
                self.star,
                (*one).to_string(),
            ),
            names => {
                let list = names.join(", ");
                let shown = names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>();
                let (last, rest) = shown.split_last().expect("two or more");
                d.fix(
                    format!(
                        "this module uses {} and {last} from `{path}`: `use {path}::{{{list}}};`",
                        rest.join(", ")
                    ),
                    self.star,
                    format!("{{{list}}}"),
                )
            }
        };
        let last = path.rsplit("::").next().unwrap_or(path);
        if self.target.is_none() || matches!(last, "self" | "crate" | "super") {
            return d;
        }
        let example = match (self.target, used.first()) {
            (_, Some(name)) => format!("{last}::{name}"),
            (Some(Def::Item(_)), None) => format!("{last}::Variant"),
            _ => format!("{last}::name"),
        };
        let what = match self.target {
            Some(Def::Item(_)) => "enum",
            _ => "module",
        };
        if self.in_scope {
            d.help(format!(
                "or write each name through its {what}: `{example}`"
            ))
        } else {
            d.help(format!(
                "or import the {what}, `use {path};`, and write `{example}`"
            ))
        }
    }
}
