//! Checked source revisions for closed libraries. A runtime caller observes
//! the declared signature of a monomorphic function. Following the outgoing
//! references of reachable declarations is sufficient when only a body
//! changed. Keep types, implementations, annotated functions and generic
//! functions in the active environment. Follow resolved edges for unchanged
//! uses and conservatively demand homonyms for new or indirect references.
use proverb_syntax::{Kind, Node, Parsed, SourceText, parse_direct_captures, reparse_module};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

// A direct std import always selects from the same checked prefix. Keep
// the binding in every projection, even if it is unused in that slice.
fn direct_std_import(item: Node<'_>, text: &str) -> bool {
    item.children()
        .map(|n| n.kind())
        .eq([Kind::Use, Kind::UseTree, Kind::Semi])
        && item.child(Kind::UseTree).is_some_and(|path| {
            path.children()
                .next()
                .is_some_and(|n| n.kind() == Kind::Ident && n.text(text) == "std")
                && path.child(Kind::ColonColon).is_some()
                && path.children().all(|n| match n.kind() {
                    Kind::Ident | Kind::ColonColon => true,
                    Kind::ImportList => n.children().all(|entry| match entry.kind() {
                        Kind::LBrace | Kind::RBrace | Kind::Comma => true,
                        Kind::UseTree => entry.children().map(|p| p.kind()).eq([Kind::Ident]),
                        _ => false,
                    }),
                    _ => false,
                })
        })
}

// Keep the declaration itself as a root. A tuple of scalar inputs
// has the same dependency rules as a scalar. The declaration header
// stays byte-identical. No named components, calls or new binders.
fn input_initializer(item: Node<'_>, text: &str) -> Option<usize> {
    if item.kind() != Kind::ConstItem || item.child(Kind::Attr).is_some() {
        return None;
    }
    let ty = item.children().find(|n| n.kind().is_type_node())?;
    if !ty
        .subtree()
        .filter(|n| !n.is_token())
        .all(|n| match n.kind() {
            Kind::TupleType | Kind::PathSeg => true,
            Kind::PathType => matches!(
                n.text(text),
                "bool"
                    | "char"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
            ),
            _ => false,
        })
    {
        return None;
    }
    let start = item.child(Kind::Eq)?.span().end;
    let simple = item
        .subtree()
        .filter(|n| !n.is_token() && n.span().start >= start)
        .all(|n| {
            matches!(
                n.kind(),
                Kind::Lit
                    | Kind::TupleExpr
                    | Kind::ParenExpr
                    | Kind::PrefixExpr
                    | Kind::BinExpr
                    | Kind::PathExpr
                    | Kind::PathSeg
            )
        });
    simple.then_some(start as usize)
}

// If a constant appears in a signature, changing it can affect any
// caller of that signature. In this case admit edits to function bodies
// only. The check includes unresolved names and is conservative across
// modules, including names shadowed at a use.
fn mentions_in_header(item: Node<'_>, text: &str, constants: &BTreeSet<String>) -> bool {
    let limit = match item.kind() {
        Kind::FnItem | Kind::MacroItem => item.child(Kind::Block),
        Kind::ConstItem => item.child(Kind::Eq),
        _ => None,
    }
    .map_or(item.end_index(), |n| n.index());
    references(item)
        .take_while(|n| n.index() < limit)
        .any(|n| constants.contains(n.text(text)))
}

// Configuration may select a different tree. Match checked identities
// by the original source range, as for ordinary name answers.
type ClassUses = BTreeMap<(u32, u32), &'static str>;

// The resolver has checked each parameter query before the driver
// publishes a record. Its predicates are evaluated on declarations and
// never reach runtime callback lowering. Recognize only the method chain
// of a top-level generator binding or a direct splice. An ordinary
// expression in the quoted function is outside both contexts.
fn parameter_filters(decl: Node<'_>, text: &str, classes: &mut ClassUses) {
    let Some(block) = decl.child(Kind::Block) else {
        return;
    };
    let bindings = block.children().filter(|n| n.kind() == Kind::LetStmt);
    let splices = block.subtree().filter(|n| n.kind() == Kind::Splice);
    for site in bindings.chain(splices) {
        let Some(mut query) = site.child(Kind::MethodCall) else {
            continue;
        };
        if !query
            .child(Kind::Ident)
            .is_some_and(|n| n.text(text) == "len")
        {
            continue;
        }
        while let Some(call) = query.child(Kind::MethodCall) {
            if call
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == "filter")
                && let Some(predicate) = call
                    .child(Kind::Args)
                    .and_then(|a| a.child(Kind::ClosureExpr))
            {
                let span = predicate.span();
                classes.insert((span.start, span.end), "ParameterFilter");
            }
            query = call;
        }
    }
}

// A successful fallible invocation has the same dependencies on its
// inputs as a plain generator. The checked definition and the entire
// invocation remain roots. Never infer an output from an arbitrary
// Result, including an expression macro or a user-defined namesake.
fn declaration_marker(
    r: &proverb_resolve::Resolved,
    file: usize,
    ty: Node<'_>,
) -> Option<proverb_resolve::ItemId> {
    fn segment(ty: Node<'_>) -> Option<Node<'_>> {
        if ty.kind() != Kind::PathType || ty.child(Kind::ValueArgs).is_some() {
            return None;
        }
        ty.children().filter(|n| n.kind() == Kind::PathSeg).last()
    }
    let marker = |path: Node<'_>| {
        let name = path.child(Kind::Ident)?;
        match r.files[file].uses.def(name.index())? {
            proverb_resolve::Def::Item(id) => Some(id),
            _ => None,
        }
    };
    let path = segment(ty)?;
    let id = marker(path)?;
    if !r.world.is_lang(id, "result") {
        return Some(id);
    }
    let mut args = path
        .child(Kind::GenericArgs)?
        .children()
        .filter(|n| !n.is_token());
    let success = segment(args.next()?)?;
    let error = segment(args.next()?)?;
    if args.next().is_some()
        || success.child(Kind::GenericArgs).is_some()
        || error.child(Kind::GenericArgs).is_some()
        || !r.world.is_lang(marker(error)?, "macros.error")
    {
        return None;
    }
    let code = marker(success)?;
    (r.world.is_lang(code, "macros.fn") || r.world.is_lang(code, "macros.items")).then_some(code)
}

fn class_uses(r: &proverb_resolve::Resolved, file: usize) -> ClassUses {
    let mut classes = ClassUses::new();
    let tree = &r.world.files[file].parsed.tree;
    // The retained source includes each definition and its sites.
    // Reconstruct generated headers from this source after projection.
    // A homonym or a use of an imported macro takes the full path.
    let mut definitions = BTreeMap::new();
    for decl in tree
        .root()
        .children()
        .filter(|c| c.kind() == Kind::MacroItem)
    {
        let result = decl
            .child(Kind::Ret)
            .and_then(|n| n.only_child())
            .and_then(|ty| declaration_marker(r, file, ty));
        let Some(id) = result else {
            continue;
        };
        let mut nested = decl.declarations();
        let class = if r.world.is_lang(id, "macros.impl")
            && nested.next().is_some_and(|n| n.kind() == Kind::ImplItem)
            && nested.next().is_none()
        {
            "Impl"
        } else if ["macros.struct", "macros.enum", "macros.fn", "macros.items"]
            .iter()
            .any(|key| r.world.is_lang(id, key))
            && decl
                .declarations()
                .all(|n| matches!(n.kind(), Kind::FnItem | Kind::StructItem | Kind::EnumItem))
        {
            "Module"
        } else {
            continue;
        };
        let span = decl.span();
        classes.insert((span.start, span.end), class);
        definitions.insert(decl.index(), class);
        if r.world.is_lang(id, "macros.fn") {
            parameter_filters(decl, &r.world.files[file].text, &mut classes);
        }
    }
    for u in &r.files[file].uses {
        if let proverb_resolve::Def::Item(id) = u.def
            && r.world.item(id).file.0 as usize == file
            && let Some(&class) = definitions.get(&r.world.item(id).node)
        {
            let span = tree.node(u.at).span();
            classes.insert((span.start, span.end), class);
        }
        if let proverb_resolve::Def::Builtin(i) = u.def
            && let (name @ ("Copy" | "Literal"), "marker", _) =
                proverb_resolve::names::BUILTIN[i as usize]
        {
            let span = tree.node(u.at).span();
            classes.insert((span.start, span.end), name);
        }
    }
    classes
}

// Copy and Literal only set flags on the retained declaration. A whole
// bound must be the marker itself, with no path prefix or arguments.
fn retained_class(node: Node<'_>, classes: &ClassUses) -> bool {
    if node.kind() == Kind::ClosureExpr {
        let span = node.span();
        return classes.get(&(span.start, span.end)) == Some(&"ParameterFilter");
    }
    if node.kind() == Kind::MacroItem {
        let span = node.span();
        return matches!(
            classes.get(&(span.start, span.end)),
            Some(&"Impl" | &"Module")
        );
    }
    if node.kind() == Kind::MacroInvocation {
        let name = node
            .child(Kind::BangExpr)
            .and_then(|call| call.child(Kind::PathExpr))
            .and_then(|path| path.only_child())
            .filter(|part| part.kind() == Kind::PathSeg)
            .and_then(|part| part.only_child())
            .filter(|part| part.kind() == Kind::Ident);
        return name.is_some_and(|n| {
            let span = n.span();
            classes.get(&(span.start, span.end)) == Some(&"Module")
        });
    }
    if !node
        .parent()
        .is_some_and(|p| matches!(p.kind(), Kind::StructItem | Kind::EnumItem))
    {
        return false;
    }
    let mut retained = false;
    for bound in node.children().filter(|n| n.kind() == Kind::Bound) {
        let span = bound.span();
        match classes.get(&(span.start, span.end)) {
            Some(&"Copy") => (),
            Some(&"Literal" | &"Impl" | &"Module") => retained = true,
            _ => return false,
        }
    }
    retained
}

fn supported(parsed: &Parsed, text: &str, mut classes: impl FnMut(Node<'_>) -> bool) -> bool {
    parsed.diags.is_empty()
        && parsed.tree.all().all(|node| match node.kind() {
            Kind::Attr => node
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == "test"),
            Kind::FnItem => node.declarations().next().is_none(),
            Kind::MacroItem => {
                node.child(Kind::Attr).is_none()
                    && (node.declarations().next().is_none() || classes(node))
            }
            // A registration relates two paths. Retain it only when
            // both their bindings can be verified on a cold load.
            Kind::DeriveItem => false,
            Kind::MacroInvocation | Kind::ClosureExpr => classes(node),
            Kind::UseItem => direct_std_import(node, text),
            // Calls of fixed templates have an ordinary resolved callee.
            Kind::BangExpr => node.child(Kind::PathExpr).is_some(),
            Kind::ImplItem => {
                node.child(Kind::For).is_none()
                    && node
                        .declarations()
                        .all(|child| child.kind() == Kind::FnItem)
            }
            Kind::Bounds => node.child(Kind::Hash).is_none() || classes(node),
            Kind::DeriveArgs
            | Kind::Logic
            | Kind::Trusted
            | Kind::Export
            | Kind::Extern
            | Kind::Static
            | Kind::CfgExpr
            | Kind::LeftOut
            | Kind::FormatLit
            | Kind::ClosureType => false,
            _ => true,
        })
}

/// Each file with its text and its tree.
pub(crate) type Files = BTreeMap<PathBuf, (SourceText, Parsed)>;

#[derive(Serialize, Deserialize)]
struct Module {
    parent: Option<usize>,
    path: PathBuf,
    first: usize,
    end: usize,
    source: usize,
    len: usize,
}

#[derive(Serialize, Deserialize)]
struct Directory {
    modules: usize,
    directory: usize,
    roots: Vec<usize>,
    names: usize,
    // Exact results from this generation's conservative name index.
    // A missing key still goes through the full index.
    inline_names: Vec<(u64, Option<u32>)>,
    source_bytes: usize,
    count: usize,
    // A generated body has no slot for incoming evaluation reads.
    // Older archives provide no evidence that all its users are runtime.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    runtime_sites: bool,
}

// Both ordered tables use fixed-width rows. The interface and body
// intervals refer to the same immutable source revision. A declaration
// slot is private to that revision and never becomes a compiler identity.
const ITEM: usize = 16;
// Edge offsets are one-based byte offsets into a table of u32s. The
// otherwise unused second bit distinguishes a code entry, whose row
// points to [outgoing offset, caller count, callers...]. The outgoing
// offset retains the ordinary encoding, including zero for no targets.
const CODE: usize = 2;

fn code_signature(item: Node<'_>, text: &str) -> bool {
    // Only direct standard imports are admitted. A name containing
    // Expr conservatively adds a dependency, never removes one.
    item.kind() == Kind::MacroItem
        || (item.kind() == Kind::FnItem
            && item.children().any(|part| {
                matches!(part.kind(), Kind::Params | Kind::Ret) && part.text(text).contains("Expr")
            }))
}

// Sample one start per 4 KiB of item rows. The samples cover 524,288
// slots per 8 KiB page. Offsets restart at each module's first slot.
const STRIDE: usize = 256;
// Parallel fixed-width tables in loader, path-hash and parent-slot order.
// Large packages read the keys they search plus the selected path records.
const MODULE: usize = 32;
fn path_key(path: &Path) -> u64 {
    u64::from_le_bytes(
        blake3::hash(path.as_os_str().as_encoded_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

fn module_table(modules: &[Module]) -> Option<Vec<u8>> {
    let mut paths = Vec::new();
    let mut children = Vec::new();
    let mut data = Vec::new();
    let mut rows = Vec::new();
    for (id, module) in modules.iter().enumerate() {
        let id = u32::try_from(id).ok()?;
        paths.push((path_key(&module.path), id));
        children.push((
            match module.parent {
                Some(slot) => u32::try_from(slot).ok()?,
                None => u32::MAX,
            },
            id,
        ));
        let at = data.len();
        serde_json::to_writer(&mut data, module).ok()?;
        rows.push([module.end, at, data.len()]);
    }
    paths.sort_unstable();
    children.sort_unstable();
    let mut out = Vec::new();
    for ((row, (hash, id)), (parent, child)) in rows.into_iter().zip(paths).zip(children) {
        for n in row {
            out.extend(u32::try_from(n).ok()?.to_le_bytes());
        }
        out.extend(hash.to_le_bytes());
        for n in [id, parent, child] {
            out.extend(n.to_le_bytes());
        }
    }
    out.extend(data);
    Some(out)
}

const NAME: usize = 12;

// A binary search across the entire sorted table would touch unrelated
// pages even for absent names. Partition by the high end of the hash
// product so that equal hashes always stay in the same search interval.
fn buckets(names: usize) -> usize {
    names.div_ceil(128)
}
fn bucket(hash: u64, names: usize) -> usize {
    ((hash as u128 * buckets(names) as u128) >> 64) as usize
}

// A declaration's own binding is not a reference.
fn references(node: proverb_syntax::Node<'_>) -> impl Iterator<Item = proverb_syntax::Node<'_>> {
    let own = node
        .child(Kind::Ident)
        .filter(|_| {
            matches!(
                node.kind(),
                Kind::FnItem | Kind::MacroItem | Kind::ConstItem
            )
        })
        .map(|n| n.span());
    node.subtree()
        .filter(move |n| n.kind() == Kind::Ident && Some(n.span()) != own)
}

// Ordinary functions mentioned in a quote are runtime reads. A splice
// switches back to the evaluator, including inside a nested expression.
fn evaluation(n: Node<'_>, active: bool, ids: &mut BTreeSet<u32>) {
    let active = match n.kind() {
        Kind::TemplateExpr => false,
        Kind::Splice => true,
        Kind::Ident if active => {
            ids.insert(n.span().start);
            return;
        }
        _ => active,
    };
    for child in n.children() {
        evaluation(child, active, ids);
    }
}

// The ordinary edges are already encoded in the snapshot. Traverse just
// the scalar closure from each code root, stopping at code signatures.
// A runtime caller of the same function does not observe its body.
fn scalar_users(
    users: &mut BTreeMap<u32, Vec<u32>>,
    mut pending: BTreeSet<(u32, u32)>,
    data: &[u8],
    edges: &[u8],
) -> Option<()> {
    let mut shared = BTreeMap::<u32, Vec<u32>>::new();
    while let Some((target, caller)) = pending.pop_first() {
        if users.contains_key(&target) {
            continue;
        }
        let at = (target as usize).checked_mul(ITEM)?;
        let row = data.get(at..at + ITEM)?;
        if word(&row[4..8]) == word(&row[8..12]) {
            continue;
        }
        let incoming = shared.entry(target).or_default();
        let first = incoming.is_empty();
        incoming.push(caller);
        let offset = word(&row[12..16]);
        if first && offset != 0 {
            let at = offset - 1;
            let count = word(edges.get(at..at + 4)?);
            let start = at + 4;
            for dest in edges
                .get(start..start.checked_add(count.checked_mul(4)?)?)?
                .as_chunks::<4>()
                .0
            {
                pending.insert((u32::from_le_bytes(*dest), target));
            }
        }
    }
    users.append(&mut shared);
    Some(())
}

fn name_key(name: &str) -> u64 {
    u64::from_le_bytes(
        blake3::hash(name.as_bytes()).as_bytes()[..8]
            .try_into()
            .unwrap(),
    )
}

// A checked private forwarding function can be demanded by its published
// name, just like a written function. Its invocation is the source slot
// that recreates it. Keep the defining macro and its helpers as roots.
// Restrict this to one runtime-only module with one output per invocation.
// Other environments may need an output for evaluation, exports or lookup
// independently of any ordinary runtime reference.
fn private_forwarders(
    parsed: &Parsed,
    text: &str,
    resolved: &proverb_resolve::Resolved,
) -> Option<BTreeMap<(u32, u32), (u32, u64)>> {
    let file = resolved.world.files.last()?;
    let expansion = file.expansion.as_ref()?;
    let mut sites = 0;
    for item in parsed.tree.root().children() {
        match item.kind() {
            Kind::UseItem => {}
            Kind::FnItem if !code_signature(item, text) => {}
            Kind::MacroItem => {
                let mut decls = item.declarations();
                let output = decls.next()?;
                if decls.next().is_some()
                    || output.kind() != Kind::FnItem
                    || output.child(Kind::Params)?.child(Kind::Splice).is_none()
                    || output.child(Kind::Splice)?.child(Kind::PathExpr).is_none()
                {
                    return None;
                }
            }
            Kind::MacroInvocation => {
                Retarget::argument(item)?;
                sites += 1;
            }
            _ => return None,
        }
    }
    if expansion.origins.len() != sites {
        return None;
    }
    // Use the resolver's actual output and origin. Never derive the
    // identifier from a string argument or assume a parameter order.
    let mut outputs = file
        .parsed
        .tree
        .root()
        .children()
        .filter(|n| n.span().start >= expansion.written);
    let mut result = BTreeMap::new();
    for origin in &expansion.origins {
        let item = outputs.next()?;
        if item.kind() != Kind::FnItem
            || item.span().start < origin.generated.start
            || item.span().end > origin.generated.end
            || item.children().any(|n| {
                matches!(
                    n.kind(),
                    Kind::Vis | Kind::Attr | Kind::Generics | Kind::Needs | Kind::Gives
                )
            })
            || code_signature(item, &file.text)
        {
            return None;
        }
        let ident = item.child(Kind::Ident)?;
        let site = (origin.at.start, origin.at.end);
        if result
            .insert(site, (ident.span().start, name_key(ident.text(&file.text))))
            .is_some()
        {
            return None;
        }
    }
    outputs.next().is_none().then_some(result)
}

// Translate checked resolution answers back into this snapshot's declaration
// slots. Generated items and type-directed members without a direct binding
// still use the conservative candidate table. Never persist FileId or ItemId.
fn answers(
    resolved: Option<&proverb_resolve::Resolved>,
    file: usize,
    modules: &[Module],
    bindings: &BTreeMap<(usize, u32), u32>,
) -> BTreeMap<u32, u32> {
    let mut results = BTreeMap::new();
    let Some(r) = resolved else {
        return results;
    };
    let world = &r.world;
    let base = world.files.len() - modules.len();
    let input = &world.files[base + file];
    for usage in &r.files[base + file].uses {
        let target = match usage.def {
            proverb_resolve::Def::Item(id) => {
                let item = world.item(id);
                (item.file.0 as usize)
                    .checked_sub(base)
                    .and_then(|f| bindings.get(&(f, item.name_span.start)).copied())
            }
            proverb_resolve::Def::Module(id) => world
                .module(id)
                .files
                .first()
                .and_then(|f| (f.0 as usize).checked_sub(base))
                .and_then(|f| modules.get(f)?.parent)
                .and_then(|n| u32::try_from(n).ok()),
            _ => None,
        };
        if let Some(target) = target {
            let token = input.parsed.tree.node(usage.at);
            results.insert(token.span().start, target);
        }
    }
    results
}

pub(crate) struct Plan {
    pub key: [u8; 32],
    pub builder: Builder,
    pub parents: Vec<Option<(usize, proverb_syntax::Span)>>,
}
impl Plan {
    pub fn finish(
        self,
        resolved: &proverb_resolve::Resolved,
        tests: bool,
    ) -> Option<([u8; 32], [u8; 32], Vec<u8>)> {
        // Configuration selects different edges from the very same sources.
        // The public id pins ordered paths and bytes. The target-specific
        // archive checksum separately binds all resolution data to that id.
        let mut revision = blake3::Hasher::new();
        revision.update(b"proverb-source-revision-v1");
        if resolved.world.files.len() < self.builder.0.len() {
            return None;
        }
        for (path, (text, _)) in &self.builder.0 {
            for part in [path.as_os_str().as_encoded_bytes(), text.as_bytes()] {
                revision.update(&(part.len() as u64).to_le_bytes());
                revision.update(part);
            }
        }
        let bytes = self.builder.record(&self.parents, Some(resolved), tests)?;
        Some((self.key, *revision.finalize().as_bytes(), bytes))
    }
}

#[derive(Default)]
pub(crate) struct Builder(pub Vec<(PathBuf, (SourceText, Parsed))>);
impl Builder {
    pub fn record(
        self,
        parents: &[Option<(usize, proverb_syntax::Span)>],
        resolved: Option<&proverb_resolve::Resolved>,
        tests: bool,
    ) -> Option<Vec<u8>> {
        let mut modules = Vec::new();
        let mut declarations = BTreeMap::new();
        let mut bindings = BTreeMap::new();
        let mut dir = Directory {
            modules: self.0.len(),
            directory: 0,
            roots: vec![],
            names: 0,
            inline_names: Vec::new(),
            source_bytes: 0,
            count: 0,
            runtime_sites: false,
        };
        let mut names = Vec::new();
        let mut data = Vec::new();
        let mut sources = Vec::new();
        let mut paths = BTreeSet::new();
        let mut macros = false;
        let mut classes = false;
        let mut constants = BTreeSet::new();
        for (path, (text, parsed)) in &self.0 {
            if !paths.insert(path) {
                return None;
            }
            let file = modules.len();
            let mut markers = None;
            if !supported(parsed, text, |node| {
                // A checked function template has already populated this
                // table before we visit its body. An ordinary closure
                // alone should never trigger a pass over all file uses.
                if node.kind() == Kind::ClosureExpr {
                    return markers.as_ref().is_some_and(|m| retained_class(node, m));
                }
                classes = true;
                let Some(r) = resolved else { return false };
                let Some(first) = r.world.files.len().checked_sub(self.0.len()) else {
                    return false;
                };
                retained_class(
                    node,
                    markers.get_or_insert_with(|| class_uses(r, first + file)),
                )
            }) {
                return None;
            }
            let forwarders = if self.0.len() == 1 && markers.is_some() {
                resolved.and_then(|r| private_forwarders(parsed, text, r))
            } else {
                None
            };
            let first = dir.count;
            for item in parsed.tree.root().children() {
                let slot = dir.count;
                let s = item.span();
                let mut body = s.end;
                match item.kind() {
                    // Keep the template and its outgoing edges. An
                    // eligible private output follows ordinary name demand.
                    Kind::MacroInvocation => {
                        dir.runtime_sites = true;
                        if let Some(&(at, name)) =
                            forwarders.as_ref().and_then(|m| m.get(&(s.start, s.end)))
                        {
                            let id = u32::try_from(slot).ok()?;
                            // Existing calls use resolved edges. New calls
                            // consult the conservative name index.
                            bindings.insert((file, at), id);
                            names.push((name, id));
                        } else {
                            dir.roots.push(slot);
                        }
                    }
                    Kind::MacroItem
                        if item.declarations().next().is_some()
                            || markers.as_ref().is_some_and(|m| retained_class(item, m)) =>
                    {
                        macros = true;
                        dir.roots.push(slot);
                    }
                    Kind::FnItem | Kind::MacroItem
                        if item.child(Kind::Attr).is_none()
                            && (item.kind() == Kind::MacroItem
                                || item.child(Kind::Generics).is_none()) =>
                    {
                        bindings.insert(
                            (file, item.child(Kind::Ident)?.span().start),
                            u32::try_from(slot).ok()?,
                        );
                        macros |= item.kind() == Kind::MacroItem;
                        body = item.child(Kind::Block)?.span().start;
                        names.push((
                            name_key(item.child(Kind::Ident)?.text(text)),
                            u32::try_from(slot).ok()?,
                        ));
                    }
                    Kind::ModItem if item.child(Kind::ItemList).is_none() => {
                        let name = item.children().filter(|n| n.kind() == Kind::Ident).last()?;
                        declarations.insert((file, name.span().start), slot);
                        names.push((name_key(name.text(text)), u32::try_from(slot).ok()?));
                    }
                    Kind::ConstItem => {
                        input_initializer(item, text)?;
                        let name = item.child(Kind::Ident)?;
                        let id = u32::try_from(slot).ok()?;
                        bindings.insert((file, name.span().start), id);
                        constants.insert(name.text(text).to_owned());
                        names.push((name_key(name.text(text)), id));
                        dir.roots.push(slot);
                    }
                    Kind::UseItem
                    | Kind::ImplItem
                    | Kind::EnumItem
                    | Kind::StructItem
                    | Kind::FnItem => dir.roots.push(slot),
                    _ => return None,
                }
                for value in [s.start, body, s.end] {
                    data.extend(value.to_le_bytes())
                }
                data.extend(0u32.to_le_bytes());
                dir.count += 1;
            }
            let parent = match parents.get(file).copied().flatten() {
                Some((outer, span)) => Some(*declarations.get(&(outer, span.start))?),
                None => None,
            };
            modules.push(Module {
                parent,
                path: path.clone(),
                first,
                end: dir.count,
                source: sources.len(),
                len: text.len(),
            });
            sources.extend_from_slice(text.as_bytes());
        }
        if declarations.len() != modules.iter().filter(|m| m.parent.is_some()).count() {
            return None;
        }
        let table = module_table(&modules)?;
        dir.directory = table.len();
        if names.is_empty() {
            return None;
        }
        names.sort_unstable();
        dir.names = names.len();
        // Cache the first few reference queries from editable bodies.
        // Bound extra hashing, even if a name repeats. Both targets
        // sample ordinary declarations so their page offsets agree.
        const SAMPLE: usize = 64;
        let mut sample = Vec::new();
        // Persist target slots only within this immutable generation.
        // Empty adjacency lists need no payload or read on restart.
        let mut edges = Vec::new();
        // Only a package with macros needs the incoming edges. Populate
        // these from the same resolution answers and conservative fallback
        // as the ordinary outgoing edges. Slot numbers are revision local.
        if (classes || !constants.is_empty()) && !macros {
            return None;
        }
        let editable_constants = !constants.is_empty()
            && !self.0.iter().any(|(_, (text, parsed))| {
                parsed
                    .tree
                    .root()
                    .children()
                    .any(|n| mentions_in_header(n, text, &constants))
            });
        let mut users = BTreeMap::<u32, Vec<u32>>::new();
        let mut scalar = BTreeSet::new();
        dir.runtime_sites &= constants.is_empty();
        if macros {
            for ((_, (text, parsed)), module) in self.0.iter().zip(&modules) {
                for (slot, item) in (module.first..).zip(parsed.tree.root().children()) {
                    if code_signature(item, text)
                        || (editable_constants && item.kind() == Kind::ConstItem)
                    {
                        // Only declaration templates, with no computed
                        // code or scalar consumers, admit retargeting.
                        if dir.runtime_sites
                            && (item.kind() != Kind::MacroItem
                                || item.declarations().next().is_none())
                        {
                            dir.runtime_sites = false;
                        }
                        users.insert(u32::try_from(slot).ok()?, vec![]);
                    }
                }
            }
        }
        let mut slot = 0;
        for (file, (_, (text, parsed))) in self.0.into_iter().enumerate() {
            let answers = answers(resolved, file, &modules, &bindings);
            for item in parsed.tree.root().children() {
                let mut targets = BTreeSet::new();
                let mut unresolved = BTreeSet::new();
                let mut reads = BTreeSet::new();
                let mut guessed = BTreeSet::new();
                let current = u32::try_from(slot).ok()?;
                if macros
                    && users.contains_key(&current)
                    && let Some(block) = item.child(Kind::Block)
                {
                    evaluation(block, true, &mut reads);
                }
                // The only supported attribute is #[test]. Its declaration
                // is removed by configuration in production, before lookup.
                let ordinary = item.child(Kind::Attr).is_none();
                if item.kind() != Kind::ModItem && (tests || ordinary) {
                    let editable = ordinary && matches!(item.kind(), Kind::ImplItem | Kind::FnItem);
                    for token in references(item) {
                        let binding = answers.get(&token.span().start);
                        let computes = !reads.is_empty() && reads.contains(&token.span().start);
                        if let Some(&target) = binding {
                            targets.insert(target);
                            if computes {
                                scalar.insert((target, current));
                            }
                        }
                        let remember = editable && sample.len() < SAMPLE;
                        if binding.is_none() || remember {
                            let hash = name_key(token.text(&text));
                            if remember {
                                sample.push(hash);
                            }
                            if binding.is_none() {
                                unresolved.insert(hash);
                                if computes {
                                    guessed.insert(hash);
                                }
                            }
                        }
                    }
                }
                for hash in unresolved {
                    let first = names.partition_point(|&(key, _)| key < hash);
                    for &(key, target) in &names[first..] {
                        if key != hash {
                            break;
                        }
                        targets.insert(target);
                        if guessed.contains(&hash) {
                            scalar.insert((target, current));
                        }
                    }
                }
                if macros {
                    for target in &targets {
                        if let Some(incoming) = users.get_mut(target) {
                            incoming.push(u32::try_from(slot).ok()?);
                        }
                    }
                }
                if !targets.is_empty() {
                    let offset = u32::try_from(edges.len() + 1).ok()?;
                    data[slot * ITEM + 12..(slot + 1) * ITEM]
                        .copy_from_slice(&offset.to_le_bytes());
                    edges.extend(u32::try_from(targets.len()).ok()?.to_le_bytes());
                    for target in targets {
                        edges.extend(target.to_le_bytes());
                    }
                }
                slot += 1;
            }
        }
        if !scalar.is_empty() {
            scalar_users(&mut users, scalar, &data, &edges)?;
        }
        for (slot, incoming) in users {
            let at = slot as usize * ITEM + 12;
            let offset = u32::try_from(edges.len() + 1).ok()? | CODE as u32;
            edges.extend_from_slice(&data[at..at + 4]);
            data[at..at + 4].copy_from_slice(&offset.to_le_bytes());
            edges.extend(u32::try_from(incoming.len()).ok()?.to_le_bytes());
            for caller in incoming {
                edges.extend(caller.to_le_bytes());
            }
        }
        sample.sort_unstable();
        sample.dedup();
        for hash in sample {
            let first = names.partition_point(|&(key, _)| key < hash);
            let mut slots = names[first..].iter().take_while(|(key, _)| *key == hash);
            let target = slots.next().map(|&(_, slot)| slot);
            // Collisions and homonyms must still demand every candidate.
            if slots.next().is_none() {
                dir.inline_names.push((hash, target));
            }
        }
        // Configuration can change edge counts. Put edges after sources so this
        // cannot shift the shared name index or source pages.
        dir.source_bytes = sources.len();
        let mut cursor = 0;
        for bin in 0..=buckets(dir.names) {
            while cursor < dir.names && bucket(names[cursor].0, dir.names) < bin {
                cursor += 1;
            }
            data.extend(u32::try_from(cursor).ok()?.to_le_bytes());
        }
        for (key, slot) in names {
            data.extend(key.to_le_bytes());
            data.extend(slot.to_le_bytes())
        }
        let mut out = Vec::new();
        let meta = serde_json::to_vec(&dir).ok()?;
        out.extend(u32::try_from(meta.len()).ok()?.to_le_bytes());
        out.extend(meta);
        out.extend(table);
        let items = out.len();
        out.extend(data);
        out.extend(sources);
        out.extend(edges);
        // Keep the original page boundaries for all other lookups.
        // Slot zero never splits a module's search interval.
        for slot in (STRIDE..dir.count).step_by(STRIDE) {
            let at = items + slot * ITEM;
            out.extend_from_within(at..at + 4);
        }
        Some(out)
    }
}

pub(crate) struct Projection {
    pub files: Files,
    pub order: Vec<PathBuf>,
    pub restored: usize,
    pub omitted: usize,
    pub lookups: usize,
    pub name_probes: usize,
    pub available: usize,
    pub decoded: usize,
}
pub(crate) mod archive;
use crate::pipeline::SourceEdit;
use archive::Archive;
use std::sync::Arc;

struct Index {
    dir: Directory,
    archive: Arc<Archive>,
    decoded: std::cell::Cell<usize>,
    table: usize,
    samples: usize,
    items: usize,
    edges: usize,
    bins: usize,
    names: usize,
    sources: usize,
}
fn word(bytes: &[u8]) -> usize {
    u32::from_le_bytes(bytes.try_into().unwrap()) as usize
}
impl Index {
    fn decode(archive: Arc<Archive>) -> Option<Self> {
        let len = word(&archive.array::<4>(0)?);
        let dir: Directory = serde_json::from_slice(&archive.read(4, len)?).ok()?;
        let table = 4 + len;
        let items = table.checked_add(dir.directory)?;
        let blocks = dir.count.saturating_sub(1) / STRIDE;
        let samples = archive.len.checked_sub(blocks.checked_mul(4)?)?;
        let bins = items.checked_add(dir.count.checked_mul(ITEM)?)?;
        let names = bins.checked_add((buckets(dir.names) + 1) * 4)?;
        let sources = names.checked_add(dir.names.checked_mul(NAME)?)?;
        let edges = sources.checked_add(dir.source_bytes)?;
        if edges > samples || dir.modules.checked_mul(MODULE)? > dir.directory {
            return None;
        }
        Some(Self {
            dir,
            archive,
            decoded: std::cell::Cell::new(0),
            table,
            samples,
            items,
            edges,
            bins,
            names,
            sources,
        })
    }
    fn cell(&self, id: usize, col: usize) -> Option<usize> {
        if id >= self.dir.modules {
            return None;
        }
        Some(word(
            &self.archive.array::<4>(self.table + id * MODULE + col)?,
        ))
    }
    fn module(&self, id: usize) -> Option<Module> {
        self.decoded.set(self.decoded.get() + 1);
        let start = self.cell(id, 4)?;
        let end = self.cell(id, 8)?;
        let at = self.table + self.dir.modules * MODULE;
        if at.checked_add(end)? > self.items {
            return None;
        }
        let module: Module =
            serde_json::from_slice(&self.archive.read(at + start, end.checked_sub(start)?)?)
                .ok()?;
        (module.source.checked_add(module.len)? <= self.dir.source_bytes).then_some(module)
    }
    fn by_path(&self, path: &Path) -> Option<usize> {
        let hash = path_key(path);
        let key = |i| {
            Some(u64::from_le_bytes(
                self.archive.array(self.table + i * MODULE + 12)?,
            ))
        };
        let mut i = lower_bound(0, self.dir.modules, |i| Some(key(i)? < hash))?;
        while i < self.dir.modules && key(i)? == hash {
            let id = self.cell(i, 20)?;
            if self.module(id)?.path == path {
                return Some(id);
            }
            i += 1;
        }
        None
    }
    fn child(&self, slot: usize) -> Option<usize> {
        let i = lower_bound(0, self.dir.modules, |i| Some(self.cell(i, 24)? < slot))?;
        (self.cell(i, 24)? == slot).then_some(())?;
        self.cell(i, 28)
    }
    // Only compare samples strictly inside this module. The first
    // partial block may start in a different file. A probe into it must
    // still stay within the module, including on a miss before item zero.
    fn preceding_start(&self, module: &Module, offset: usize) -> Option<usize> {
        if module.first >= module.end || module.end > self.dir.count {
            return None;
        }
        let after = lower_bound(
            module.first / STRIDE + 1,
            module.end.div_ceil(STRIDE),
            |block| {
                let at = self.samples + (block - 1) * 4;
                Some(word(&self.archive.array::<4>(at)?) <= offset)
            },
        )?;
        let start = module.first.max((after - 1) * STRIDE);
        let end = module.end.min(after * STRIDE);
        let next = lower_bound(start, end, |i| Some(self.row(i)?[0] <= offset))?;
        (next > start).then(|| next - 1)
    }
    fn row(&self, i: usize) -> Option<[usize; 4]> {
        if i >= self.dir.count {
            return None;
        }
        let r = self.archive.array::<ITEM>(self.items + i * ITEM)?;
        Some([
            word(&r[..4]),
            word(&r[4..8]),
            word(&r[8..12]),
            word(&r[12..]),
        ])
    }
    fn outgoing(&self, offset: usize) -> Option<usize> {
        if offset & CODE == 0 {
            return Some(offset);
        }
        let at = self.edges.checked_add((offset & !CODE).checked_sub(1)?)?;
        let plain = word(&self.archive.array::<4>(at)?);
        (plain & CODE == 0).then_some(plain)
    }

    // Start only at the changed code body. Reading a macro to check an
    // ordinary edit must not wake its other callers. Stop at runtime
    // functions, whose own callers still depend only on their signatures.
    fn callers(&self, changed: usize, pending: &mut BTreeSet<usize>) -> Option<()> {
        let mut seen = BTreeSet::new();
        let mut queue = BTreeSet::from([changed]);
        while let Some(slot) = queue.pop_first() {
            if slot >= self.dir.count {
                return None;
            }
            if seen.insert(slot) {
                let [_, _, _, offset] = self.row(slot)?;
                if offset & CODE != 0 {
                    self.follow((offset & !CODE).checked_add(4)?, &mut queue)?;
                }
                pending.insert(slot);
            }
        }
        Some(())
    }

    fn follow(&self, offset: usize, pending: &mut BTreeSet<usize>) -> Option<()> {
        if offset == 0 {
            return Some(());
        }
        let at = self.edges.checked_add(offset - 1)?;
        let len = word(&self.archive.array::<4>(at)?).checked_mul(4)?;
        let start = at.checked_add(4)?;
        if start.checked_add(len)? > self.samples {
            return None;
        }
        pending.extend(
            self.archive
                .read(start, len)?
                .as_chunks::<4>()
                .0
                .iter()
                .map(|slot| word(slot)),
        );
        Some(())
    }

    fn demand(&self, hash: u64, pending: &mut BTreeSet<usize>) -> Option<()> {
        let key = |i| {
            Some(u64::from_le_bytes(
                self.archive.array(self.names + i * NAME)?,
            ))
        };
        let bin = bucket(hash, self.dir.names);
        let pair = self.archive.array::<8>(self.bins + bin * 4)?;
        let (first, end) = (word(&pair[..4]), word(&pair[4..]));
        if first > end || end > self.dir.names {
            return None;
        }
        let mut at = lower_bound(first, end, |i| Some(key(i)? < hash))?;
        while at < end && key(at)? == hash {
            pending.insert(word(&self.archive.array::<4>(self.names + at * NAME + 8)?));
            at += 1;
        }
        Some(())
    }
    fn source(&self, module: &Module, start: usize, end: usize) -> Option<String> {
        if end > module.len {
            return None;
        }
        String::from_utf8(
            self.archive
                .read(
                    self.sources + module.source + start,
                    end.checked_sub(start)?,
                )?
                .into_owned(),
        )
        .ok()
    }
}

fn lower_bound(
    mut start: usize,
    mut end: usize,
    mut pred: impl FnMut(usize) -> Option<bool>,
) -> Option<usize> {
    while start < end {
        let mid = start + (end - start) / 2;
        if pred(mid)? {
            start = mid + 1
        } else {
            end = mid
        }
    }
    Some(start)
}

// A checked module invocation can change one bare function argument.
// Identify the slot syntactically first. Prove that the emitted header
// stays identical against the actual declarations in the projection.
struct Retarget {
    module: usize,
    generator: String,
    before: String,
    after: String,
}

impl Retarget {
    fn argument(item: Node<'_>) -> Option<(Node<'_>, Node<'_>)> {
        fn ident(path: Node<'_>) -> Option<Node<'_>> {
            let part = path.only_child()?;
            let name = part.only_child()?;
            (path.kind() == Kind::PathExpr
                && part.kind() == Kind::PathSeg
                && name.kind() == Kind::Ident)
                .then_some(name)
        }
        let call = item.child(Kind::BangExpr)?;
        let mut args = call.children().filter(|n| !n.is_token());
        let generator = ident(args.next()?)?;
        let first = args.next()?;
        let arg = match args.next() {
            None => first,
            Some(second) if first.kind() == Kind::Lit => second,
            Some(second) if second.kind() == Kind::Lit => first,
            _ => return None,
        };
        args.next().is_none().then_some((generator, ident(arg)?))
    }

    fn read(module: usize, item: Node<'_>, old: &str, parsed: &Parsed, new: &str) -> Option<Self> {
        let only = parsed.tree.root().only_child()?;
        let (generator, before) = Self::argument(item)?;
        let (_, after) = Self::argument(only)?;
        if only.kind() != Kind::MacroInvocation
            || only.span().end as usize != new.len()
            || old.get(..before.span().start as usize)? != new.get(..after.span().start as usize)?
            || old.get(before.span().end as usize..)? != new.get(after.span().end as usize..)?
        {
            return None;
        }
        Some(Self {
            module,
            generator: generator.text(old).into(),
            before: before.text(old).into(),
            after: after.text(new).into(),
        })
    }

    fn check<'a>(&self, items: impl Iterator<Item = (Node<'a>, &'a str)>) -> Option<()> {
        let mut template = false;
        let mut old = None;
        let mut new = None;
        for (item, text) in items {
            let Some(name) = item.child(Kind::Ident) else {
                continue;
            };
            let ident = name.text(text);
            if item.kind() == Kind::MacroItem && ident == self.generator {
                // The checked declaration must copy its signature. The
                // output name must be literal or the unchanged Name input.
                // In particular concat(..., f.name) can invalidate callers.
                let mut decls = item.declarations();
                let output = decls.next()?;
                if template
                    || decls.next().is_some()
                    || output.kind() != Kind::FnItem
                    || output.child(Kind::Params)?.child(Kind::Splice).is_none()
                    || (output.child(Kind::Ident).is_none()
                        && output.child(Kind::Splice)?.child(Kind::PathExpr).is_none())
                {
                    return None;
                }
                template = true;
            } else if item.kind() == Kind::FnItem && (ident == self.before || ident == self.after) {
                if item.child(Kind::Attr).is_some()
                    || item.child(Kind::Generics).is_some()
                    || code_signature(item, text)
                {
                    return None;
                }
                // Both names bind in this file. Compare every byte of
                // visibility, parameters, result and contracts.
                let end = item.child(Kind::Block)?.span().start as usize;
                let header = (
                    text.get(..name.span().start as usize)?,
                    text.get(name.span().end as usize..end)?,
                );
                let slot = if ident == self.before {
                    &mut old
                } else {
                    &mut new
                };
                if slot.replace(header).is_some() {
                    return None;
                }
            }
        }
        (template && old? == new?).then_some(())
    }
}

pub(crate) fn restore(
    record: Arc<Archive>,
    pinned: Option<&SourceEdit>,
    mut read: impl FnMut(&Path) -> Option<SourceText>,
) -> Option<Projection> {
    let index = Index::decode(record)?;
    let dir = &index.dir;
    let mut files = Files::new();
    let mut edit = None;
    let mut retarget = None;
    let mut selected = BTreeMap::new();
    let range = if let Some(e) = pinned {
        let id = index.by_path(&e.path)?;
        id..id + 1
    } else {
        0..dir.modules
    };
    for id in range {
        let module = index.module(id)?;
        let mut text = SourceText::default();
        let at = index.sources + module.source;
        let first = if let Some(e) = pinned {
            (e.path == module.path).then_some(e.start)
        } else {
            text = read(&module.path)?;
            let n = module.len.min(text.len());
            let common = index.archive.common_prefix(at, &text.as_bytes()[..n])?;
            (common != module.len || text.len() != module.len).then_some(common)
        };
        if let Some(first) = first {
            if edit.is_some() {
                return None;
            }
            let changed = index.preceding_start(&module, first)?;
            let [start, header, stop, edges] = index.row(changed)?;
            if first >= stop || (header < stop && first <= header) {
                return None;
            }
            let old = index.source(&module, start, stop)?;
            let after = if let Some(e) = pinned {
                if e.start > e.end || e.end >= stop {
                    return None;
                }
                let range = e.start.checked_sub(start)?..e.end.checked_sub(start)?;
                old.get(range.clone())?;
                let mut after = old.clone();
                after.replace_range(range, &e.text);
                after
            } else {
                let suffix = module.len.checked_sub(stop)?;
                let end = text.len().checked_sub(suffix)?;
                if index
                    .archive
                    .common_prefix(at + stop, &text.as_bytes()[end..])?
                    != suffix
                {
                    return None;
                }
                text.get(start..end)?.to_owned()
            };
            let delta = isize::try_from(after.len()).ok()? - isize::try_from(old.len()).ok()?;
            u32::try_from(module.len.checked_add_signed(delta)?).ok()?;
            let parsed = parse_direct_captures(&old);
            let item = parsed.tree.root().children().next()?;
            let marked = edges & CODE != 0;
            // A scalar function can carry incoming evaluation reads
            // even when its signature is also legal at runtime.
            if (code_signature(item, &old) && !marked)
                || (marked
                    && !matches!(
                        item.kind(),
                        Kind::FnItem | Kind::MacroItem | Kind::ConstItem
                    ))
            {
                return None;
            }
            let new =
                if item.kind() == Kind::MacroInvocation && pinned.is_none() && dir.runtime_sites {
                    let new = parse_direct_captures(&after);
                    retarget = Some(Retarget::read(id, item, &old, &new, &after)?);
                    new
                } else if item.kind() == Kind::ConstItem {
                    if !marked {
                        return None;
                    }
                    let new = parse_direct_captures(&after);
                    let only = new.tree.root().child(Kind::ConstItem)?;
                    let start = input_initializer(item, &old)?;
                    if new.tree.root().children().count() != 1
                        || input_initializer(only, &after)? != start
                        || after.get(..start)? != old.get(..start)?
                        || only.span().end as usize != after.len()
                    {
                        return None;
                    }
                    new
                } else if item.kind() == Kind::MacroItem {
                    // A changed type template can change a signature without
                    // changing its written header. Recollect signatures. Keep
                    // the normal narrow path for other edits in the package.
                    if item
                        .child(Kind::Ret)
                        .is_some_and(|ret| ret.text(&old).trim() == "Type")
                    {
                        return None;
                    }
                    // The ordinary function reparser only handles FnItem.
                    // A whole declaration parse must preserve the header
                    // and occupy the entire old slot after the replacement.
                    let new = parse_direct_captures(&after);
                    let only = new.tree.root().child(Kind::MacroItem)?;
                    let start = item.child(Kind::Block)?.span().start as usize;
                    if new.tree.root().children().count() != 1
                        || only.child(Kind::Block)?.span().start as usize != start
                        || after.get(..start)? != old.get(..start)?
                        || only.span().end as usize != after.len()
                    {
                        return None;
                    }
                    new
                } else {
                    reparse_module(&old, &parsed, &after)?
                };
            if !supported(&new, &after, |n| {
                retarget.is_some() && n.kind() == Kind::MacroInvocation
            }) {
                return None;
            }
            edit = Some((changed, delta, (new, after), marked));
        }
        files.insert(module.path.clone(), (text, parse_direct_captures("")));
        selected.insert(id, module);
    }
    let (changed, delta, edited, code) = edit?;
    let mut pending: BTreeSet<_> = dir.roots.iter().copied().collect();
    pending.insert(changed);
    if code {
        index.callers(changed, &mut pending)?;
    }
    if pinned.is_none() {
        // A disk request must revalidate the complete current topology.
        pending.extend(selected.values().filter_map(|m| m.parent));
    } else if let std::collections::btree_map::Entry::Vacant(e) = selected.entry(0) {
        e.insert(index.module(0)?);
    }
    let mut active = BTreeMap::new();
    let mut lookups = 0;
    let mut name_probes = 0;
    let mut edited = Some(edited);
    while let Some(slot) = pending.pop_first() {
        if active.contains_key(&slot) {
            continue;
        }
        let id = lower_bound(0, dir.modules, |i| Some(index.cell(i, 0)? <= slot))?;
        let module = match selected.entry(id) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => e.insert(index.module(id)?),
        };
        if let Some(parent) = module.parent {
            pending.insert(parent);
        }
        let [a, _, b, edges] = index.row(slot)?;
        let shift = if module.first <= changed && changed < module.end {
            delta
        } else {
            0
        };
        let start = if slot > changed {
            a.checked_add_signed(shift)?
        } else {
            a
        };
        let (item, source) = if slot == changed {
            edited.take()?
        } else {
            let source = index.source(module, a, b)?;
            (parse_direct_captures(&source), source)
        };
        if !item.diags.is_empty() || item.tree.root().children().count() != 1 {
            return None;
        }
        if slot == changed {
            if retarget.is_some() {
                // The old input may have no other callers. Its checked
                // header must still be available for comparison.
                index.follow(index.outgoing(edges)?, &mut pending)?;
            }
            let names: BTreeSet<_> = references(item.tree.root().children().next()?)
                .map(|token| name_key(token.text(&source)))
                .collect();
            for hash in names {
                lookups += 1;
                if let Ok(i) = dir
                    .inline_names
                    .binary_search_by_key(&hash, |&(key, _)| key)
                {
                    if let Some(slot) = dir.inline_names[i].1 {
                        pending.insert(slot as usize);
                    }
                } else {
                    name_probes += 1;
                    index.demand(hash, &mut pending)?;
                }
            }
        } else {
            index.follow(index.outgoing(edges)?, &mut pending)?;
        }
        if pinned.is_some() && item.tree.root().children().next()?.kind() == Kind::ModItem {
            let child = index.child(slot)?;
            if let std::collections::btree_map::Entry::Vacant(e) = selected.entry(child) {
                e.insert(index.module(child)?);
            }
        }
        active.insert(slot, (id, start as u32, item, source));
    }
    if let Some(change) = retarget {
        let module = selected.get(&change.module)?;
        change.check(active.range(module.first..module.end).filter_map(
            |(_, (_, _, parsed, text))| {
                Some((parsed.tree.root().children().next()?, text.as_str()))
            },
        ))?;
    }
    let restored = active.len();
    let omitted = dir.count.checked_sub(restored)?;
    if omitted == 0 && pinned.is_none() {
        return None;
    }
    let mut segments = BTreeMap::<_, (String, Vec<_>)>::new();
    let mut items = BTreeMap::<_, Vec<_>>::new();
    for module in selected.values() {
        files
            .entry(module.path.clone())
            .or_insert_with(|| (SourceText::default(), parse_direct_captures("")));
    }
    for (id, offset, item, source) in active.into_values() {
        let path = &selected.get(&id)?.path;
        let offset = if pinned.is_some() {
            let (text, offsets) = segments.entry(path).or_default();
            if !text.is_empty() {
                text.push('\n');
            }
            let start = u32::try_from(text.len()).ok()?;
            offsets.push((start, offset));
            text.push_str(&source);
            u32::try_from(text.len()).ok()?;
            start
        } else {
            offset
        };
        let parsed = &mut files.get_mut(path)?.1;
        parsed
            .comments
            .extend(item.comments.into_iter().map(|mut s| {
                s.start += offset;
                s.end += offset;
                s
            }));
        items.entry(path).or_default().push((item.tree, offset));
    }
    for (path, items) in items {
        let items: Vec<_> = items.iter().map(|(tree, offset)| (tree, *offset)).collect();
        files.get_mut(path)?.1.tree.append_all(&items);
    }
    if let Some(edit) = pinned {
        for module in selected.values() {
            let changed = module.path == edit.path;
            let archive = index.archive.clone();
            let at = index.sources + module.source;
            let old_len = module.len;
            let replacement = changed.then(|| (edit.start..edit.end, edit.text.clone()));
            let (text, offsets) = segments.remove(&module.path).unwrap_or_default();
            files.get_mut(&module.path)?.0 = SourceText::projected(text, &offsets, move || {
                let mut text = String::from_utf8(archive.read(at, old_len)?.into_owned()).ok()?;
                if let Some((range, value)) = &replacement {
                    text.replace_range(range.clone(), value)
                }
                Some(text)
            });
        }
    }
    Some(Projection {
        available: dir.modules,
        decoded: index.decoded.get(),
        order: selected.values().map(|m| m.path.clone()).collect(),
        files,
        omitted,
        restored,
        lookups,
        name_probes,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    // A generated name must appear exactly once in the caller's module.
    // Other packages (including std) may independently use the same name.
    fn generated_count(fresh: &proverb_resolve::Resolved, name: &str) -> usize {
        let world = &fresh.world;
        let package = &world.packages[world.root_package().0 as usize];
        world.module(package.root).names[name].len()
    }

    fn index(parsed: &Parsed, text: &str) -> Option<Vec<u8>> {
        Builder(Vec::from([(
            PathBuf::from("lib"),
            (text.into(), parsed.clone()),
        )]))
        .record(&[], None, true)
    }
    fn open(record: &[u8]) -> Option<Arc<Archive>> {
        let key = [1; 32];
        let mut parts = archive::pack(key, record, [0; 32]);
        let head = parts.pop()?.1;
        Archive::open(key, &head, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
    }
    fn restore(record: &[u8], text: &str) -> Option<Projection> {
        super::restore(open(record)?, None, |_| Some(text.into()))
    }

    #[test]
    fn recover_private_forwarders_by_their_published_names() {
        use proverb_resolve::{PackageSource, resolve};
        let generator = include_str!("../../testkit/tests/source-runs/macro-function-ordered.prvb")
            .split_once("fn write(")
            .unwrap()
            .0;
        let src = format!(
            r#"{generator}
fn original(x: u32) -> u32 {{ x }}
fn other(x: u32) -> u32 {{ x }}
fn caller() -> u32 {{ kept(1u32) }}
fn leaf() -> u32 {{ 41u32 }}
fn spare() -> bool {{ false }}
by_mode!("kept", original);
by_mode!("next", other);
by_mode!("unused", other);
#[test] fn check() -> Result<(), u32> {{ Err(caller()) }}
"#
        );
        let resolved = resolve(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let parsed = parse_direct_captures(&src);
        for tests in [true, false] {
            let record = Builder(vec![(
                PathBuf::from("lib"),
                (src.as_str().into(), parsed.clone()),
            )])
            .record(&[], Some(&resolved), tests)
            .unwrap();
            for (edit, new, kept, next) in [
                ("41u32", "43u32", tests, false),
                ("41u32", "next(43u32)", tests, true),
                ("41u32", "caller()", true, false),
                ("kept(1u32)", "next(1u32)", false, true),
                ("kept(1u32)", "unused(1u32)", false, false),
            ] {
                let changed = src.replace(edit, new);
                let projection = restore(&record, &changed).unwrap();
                let (text, active) = projection.files.values().next().unwrap();
                let code = active
                    .tree
                    .root()
                    .children()
                    .map(|n| n.text(text))
                    .collect::<Vec<_>>()
                    .join("\n");
                assert_eq!(code.contains("\"kept\""), kept, "{code}");
                assert_eq!(code.contains("\"next\""), next, "{code}");
                assert_eq!(
                    code.contains("\"unused\""),
                    new.starts_with("unused("),
                    "{code}"
                );
                assert_eq!(code.contains("fn original("), kept, "{code}");
                assert_eq!(
                    code.contains("fn other("),
                    next || new.starts_with("unused("),
                    "{code}"
                );
                assert!(code.contains("fn note(") && code.contains(new), "{code}");
            }
            for changed in [
                src.replace("\"unused\"", "\"kept\""),
                src.replace("note(\"mut\")", "note(false)"),
                src.replace("original(x: u32)", "original(x: bool)"),
            ] {
                assert!(restore(&record, &changed).is_none(), "{changed}");
            }
        }
    }

    #[test]
    fn forwarding_demand_allows_name_last_and_keeps_public_outputs() {
        use proverb_resolve::{PackageSource, resolve};
        let private = r#"use std::macros::{Fn, Name};
macro fn copy(f: Fn, n: Name) -> Fn {
    `fn $n $(f.signature) { $f($(f.arguments)) }`
}
fn source() -> u32 { 5u32 }
copy!(source, "sibling");
fn caller() -> u32 { 41u32 }
fn spare() {}
"#;
        for public in [false, true] {
            let src = if public {
                private.replace("fn $n", "pub fn $n")
            } else {
                private.to_owned()
            };
            let resolved = resolve(PackageSource::from_example(&src));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let record = Builder(vec![(
                PathBuf::from("lib"),
                (src.as_str().into(), parse_direct_captures(&src)),
            )])
            .record(&[], Some(&resolved), true)
            .unwrap();
            for body in ["42u32", "sibling()"] {
                let projection = restore(&record, &src.replace("41u32", body)).unwrap();
                let (_, parsed) = projection.files.values().next().unwrap();
                assert_eq!(
                    parsed.tree.root().child(Kind::MacroInvocation).is_some(),
                    public || body == "sibling()"
                );
            }
        }
    }

    #[test]
    fn project_a_checked_parameter_filter_but_never_a_runtime_closure() {
        use proverb_resolve::{PackageSource, resolve};
        let src = r#"use std::macros::{Name, Fn, Mode};
macro fn count(name: Name, f: Fn) -> Fn {
    let n = f.params.filter(|p| p.mode == Mode::Ref).len();
    `fn $name() -> usize { $n }`
}
fn input(_x: &u32) -> u32 { 1u32 }
count!("shared", input);
fn spare() {}
"#;
        let inline = src
            .replace(
                "    let n = f.params.filter(|p| p.mode == Mode::Ref).len();",
                "",
            )
            .replace(
                "$n ",
                "$(f.params.rev().filter(|p| p.mode == Mode::Ref).len()) ",
            );
        for source in [src, inline.as_str()] {
            let resolved = resolve(PackageSource::from_example(source));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let parsed = parse_direct_captures(source);
            assert!(index(&parsed, source).is_none());
            let record = Builder(vec![(PathBuf::from("lib"), (source.into(), parsed))])
                .record(&[], Some(&resolved), true)
                .expect("a checked generator reads only the signature");
            let slice = restore(&record, &source.replace("1u32", "2u32")).unwrap();
            let (text, parsed) = slice.files.values().next().unwrap();
            let code = parsed
                .tree
                .root()
                .children()
                .map(|n| n.text(text))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(
                code.contains("2u32") && !code.contains("fn spare"),
                "{code}"
            );
            let fresh = resolve(PackageSource::from_example(&code));
            assert_eq!(fresh.errors(), 0, "{}", fresh.render());
            assert_eq!(generated_count(&fresh, "shared"), 1);
            for changed in [
                source.replace("Mode::Ref", "Mode::RefMut"),
                source.replace("1u32", "let f = |x| x; f(1u32)"),
                source.replace("&u32", "&mut u32"),
            ] {
                assert_ne!(source, changed);
                assert!(restore(&record, &changed).is_none(), "{changed}");
            }
            // Even with a recognized module template, an unrelated closure
            // must still go through package-wide callback lowering.
            let extra = format!("{source}fn other() {{ let f = |x| x; }}");
            let parsed = parse_direct_captures(&extra);
            assert!(parsed.diags.is_empty());
            let classes = class_uses(&resolved, resolved.world.files.len() - 1);
            assert!(!supported(&parsed, &extra, |n| retained_class(n, &classes)));
        }
    }

    #[test]
    fn retain_a_checked_success_but_reconsider_an_edited_guard() {
        use proverb_resolve::{PackageSource, resolve};
        let src = r#"use std::macros::{Name, Fn, Error};
macro fn choose(name: Name, f: Fn, fail: bool) -> Result<Fn, Error> {
    let output: Fn = `fn $name $(f.signature) { $f($(f.arguments)) }`;
    if fail { return Err(Error::at(f, "refused")); }
    Ok(output)
}
fn input() -> u32 { 43u32 }
choose!("generated", input, false);
fn spare() {}
"#;
        let resolved = resolve(PackageSource::from_example(src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let parsed = parse_direct_captures(src);
        assert!(index(&parsed, src).is_none());
        let record = Builder(vec![(PathBuf::from("lib"), (src.into(), parsed))])
            .record(&[], Some(&resolved), true)
            .expect("retain the successful template and invocation");
        let body = src.replace("43u32", "17u32");
        let projection = restore(&record, &body).expect("body-only edit");
        assert_eq!(projection.omitted, 1);
        let (text, parsed) = projection.files.values().next().unwrap();
        let code = parsed
            .tree
            .root()
            .children()
            .map(|n| n.text(text))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(!code.contains("fn spare") && code.contains("17u32"));
        let fresh = resolve(PackageSource::from_example(&code));
        assert_eq!(fresh.errors(), 0, "{}", fresh.render());
        assert_eq!(generated_count(&fresh, "generated"), 1);
        for changed in [
            src.replace("if fail", "if !fail"),
            src.replace("input, false", "input, true"),
        ] {
            assert!(restore(&record, &changed).is_none());
            let r = resolve(PackageSource::from_example(&changed));
            assert_eq!(r.errors(), 1, "{}", r.render());
            assert!(r.render().contains("refused") && !r.world.by_name.contains_key("generated"));
        }
    }

    #[test]
    fn retarget_only_when_the_generated_interface_survives() {
        use proverb_resolve::{PackageSource, resolve};
        let src = r#"use std::macros::{Name, Fn};
macro fn trace(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { note($(f.name)); $f($(f.arguments)) }`
}
fn note(_name: &str) {}
fn old(x: u32) -> u32 { x }
fn second(x: u32) -> u32 { helper(x) }
fn helper(a: u32) -> u32 { a }
fn renamed(y: u32) -> u32 { y }
fn guarded(x: u32) -> u32 needs(@(x === 2u32)) { x }
fn wider(x: u64) -> u64 { x }
fn caller() -> u32 { again(2u32) }
trace!("again", old);
fn spare() {}
"#;
        let build = |src: &str| {
            let resolved = resolve(PackageSource::from_example(src));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            Builder(vec![(
                PathBuf::from("lib"),
                (src.into(), parse_direct_captures(src)),
            )])
            .record(&[], Some(&resolved), true)
            .unwrap()
        };
        // The ordinary name and the signature can both depend on the input.
        // A caller of a renamed output may be absent from the projection.
        let dynamic = src
            .replace("Name, Fn}", "Name, Fn, concat}")
            .replace("fn $name", "fn $(concat(name, f.name))")
            .replace("again(2u32)", "againold(2u32)");
        let record = build(&dynamic);
        assert!(restore(&record, &dynamic.replace(", old);", ", second);")).is_none());
        let mixed = src.replace("Name, Fn}", "Name, Fn, Expr}")
            + "macro fn selected(n: u32) -> Expr<u32> { `$(again(n))` }";
        assert!(restore(&build(&mixed), &mixed.replace(", old);", ", second);")).is_none());
        for first in [true, false] {
            let program = if first {
                src.replace("name: Name, f: Fn", "f: Fn, name: Name")
                    .replace(r#""again", old"#, r#"old, "again""#)
            } else {
                src.to_owned()
            };
            let record = build(&program);
            let (start, _) = program.rsplit_once("old").unwrap();
            let edit = |arg: &str| format!("{start}{arg}{}", &program[start.len() + 3..]);
            let slice = restore(&record, &edit("second")).expect("same copied header");
            let (text, parsed) = slice.files.values().next().unwrap();
            let code = parsed
                .tree
                .root()
                .children()
                .map(|n| n.text(text))
                .collect::<Vec<_>>()
                .join("\n");
            for name in ["fn second", "fn helper", "fn note", "trace!"] {
                assert!(code.contains(name), "{code}");
            }
            for name in ["fn spare", "fn caller", "fn wider", "fn renamed"] {
                assert!(!code.contains(name), "{code}");
            }
            let fresh = resolve(PackageSource::from_example(&code));
            assert_eq!(fresh.errors(), 0, "{}", fresh.render());
            assert_eq!(generated_count(&fresh, "again"), 1);
            for input in [
                "renamed",
                "guarded",
                "wider",
                "absent",
                "second()",
                "second, old",
                "helper",
            ] {
                assert!(restore(&record, &edit(input)).is_none(), "{input}");
            }
            for invalid in [
                edit("second").replace("again\"", "other\""),
                edit("second").replace(");\nfn spare", "); fn illegal() {}\nfn spare"),
                edit("second").replace("fn old", "fn changed"),
            ] {
                assert!(restore(&record, &invalid).is_none(), "{invalid}");
            }
        }
    }

    #[test]
    fn module_fragments_and_sites_are_roots_after_restart() {
        use proverb_resolve::{PackageSource, resolve};
        let src = r#"use std::macros::{Name, Items, Struct, Field, concat};
macro fn declare(n: Name) -> Items {
    let field: Field = `pub key: u32`;
    let record: Struct = `pub struct $n { $field }`;
    `$record pub fn $(concat(n, "Id"))(x: u32) -> u32 { x }`
}
macro fn view<S>(s: Struct<S>) -> Struct {
    `struct $(concat(s.name, "View")) {}`
}
#[derive(view)] struct Row {}
fn caller(x: Packet, v: RowView) -> u32 { PacketId(x.key) }
declare!("Packet");
fn leaf() -> u32 { 1u32 }
fn spare() -> u32 { 8u32 }
"#;
        let parsed = parse_direct_captures(src);
        let resolved = resolve(PackageSource::from_example(src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert!(index(&parsed, src).is_none());
        let record = Builder(vec![(PathBuf::from("lib"), (src.into(), parsed))])
            .record(&[], Some(&resolved), true)
            .expect("retain the checked declaration templates and sites");
        for (old, new) in [("1u32", "2u32"), ("PacketId(x.key)", "PacketId(3u32)")] {
            let changed = src.replace(old, new);
            let projected = restore(&record, &changed).unwrap();
            let (text, parsed) = projected.files.values().next().unwrap();
            let root = parsed.tree.root();
            let count = |k| root.children().filter(|n| n.kind() == k).count();
            assert_eq!(count(Kind::MacroItem), 2);
            assert_eq!(count(Kind::MacroInvocation), 1);
            assert_eq!(count(Kind::StructItem), 1);
            assert!(projected.omitted >= 1);
            // The projection contains written inputs exactly once. A new
            // resolution can reconstruct the generated suffix.
            let code = root
                .children()
                .map(|n| n.text(text))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(!code.contains("fn spare"));
            assert!(code.contains(new));
            let fresh = resolve(PackageSource::from_example(&code));
            assert_eq!(fresh.errors(), 0, "{}", fresh.render());
            for name in ["Packet", "PacketId", "RowView"] {
                assert_eq!(generated_count(&fresh, name), 1);
            }
        }
        for (old, new) in [
            ("pub key: u32", "pub key: u64"),
            ("{ x }", "{ 0u32 }"),
            ("declare!(\"Packet\");", "declare!(\"Header\");"),
            ("#[derive(view)]", ""),
            ("struct Row {}", "struct Row { n: u32 }"),
        ] {
            let changed = src.replace(old, new);
            assert_ne!(changed, src);
            assert!(restore(&record, &changed).is_none(), "{changed}");
        }
    }

    #[test]
    fn derived_methods_preserve_their_helpers_in_a_restart_slice() {
        use proverb_resolve::{PackageSource, resolve};
        let src = r#"use std::macros::{Struct, Impl};
macro fn attach<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn value(&self) -> u32 { seed() } }`
}
#[derive(attach)] struct A {}
#[derive(attach)] struct B {}
fn seed() -> u32 { 43u32 }
fn caller(a:A) -> u32 { a.value() }
fn leaf() -> u32 { 1u32 }
fn spare() -> u32 { 8u32 }
"#;
        let parsed = parse_direct_captures(src);
        let resolved = resolve(PackageSource::from_example(src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert!(index(&parsed, src).is_none());
        let record = Builder(vec![(PathBuf::from("lib"), (src.into(), parsed))])
            .record(&[], Some(&resolved), true)
            .unwrap();
        for (before, after) in [
            ("1u32", "2u32"),
            ("a.value()", "a.value().wrapping_add(1u32)"),
            ("43u32", "42u32"),
        ] {
            let changed = src.replace(before, after);
            let slice = restore(&record, &changed).unwrap();
            let (text, parsed) = slice.files.values().next().unwrap();
            let root = parsed.tree.root();
            assert!(root.child(Kind::MacroItem).is_some());
            assert_eq!(
                root.children()
                    .filter(|c| c.kind() == Kind::StructItem)
                    .count(),
                2
            );
            let names = root
                .children()
                .filter(|c| c.kind() == Kind::FnItem)
                .map(|c| c.child(Kind::Ident).unwrap().text(text))
                .collect::<Vec<_>>();
            assert!(names.contains(&"seed"), "{names:?}");
            assert!(!names.contains(&"spare"), "{names:?}");
            assert!(slice.omitted >= 1);
        }
        for (old, new) in [
            ("seed() } }`", "42u32 } }`"),
            ("#[derive(attach)] struct A", "struct A"),
            ("struct B {}", "struct B { a: u32 }"),
        ] {
            let edit = src.replace(old, new);
            assert_ne!(src, edit);
            assert!(restore(&record, &edit).is_none(), "{edit}");
        }
    }

    #[test]
    fn option_records_keep_resolved_classes_and_reject_expansion() {
        use proverb_resolve::{PackageSource, resolve};
        let src = "use std::macros::Expr;
            #[derive(Copy, Literal)] struct Flags { on: bool }
            macro fn choose(flags: Flags) -> Expr<u32> { if flags.on { `1u32` } else { `2u32` } }
            fn caller() -> u32 { choose!(on = false) }
            fn detached() -> u32 { 4u32 }
";
        let build = |s: &str| {
            let parsed = parse_direct_captures(s);
            let resolved = resolve(PackageSource::from_example(s));
            Builder(vec![(PathBuf::from("lib"), (s.into(), parsed))]).record(
                &[],
                Some(&resolved),
                true,
            )
        };
        assert!(index(&parse_direct_captures(src), src).is_none());
        let record = build(src).unwrap();
        let changed = src.replace("on = false", "on = true");
        let slice = restore(&record, &changed).unwrap();
        assert_eq!(slice.omitted, 1);
        let (_, parsed) = slice.files.values().next().unwrap();
        let root = parsed.tree.root();
        let flags = root.child(Kind::StructItem).unwrap();
        assert!(flags.child(Kind::Bounds).is_some());
        assert!(root.child(Kind::MacroItem).is_some());
        assert!(restore(&record, &src.replace("on: bool", "on: u32")).is_none());
        assert!(build(&src.replace("Copy, Literal", "Copy, Literal, PartialEq")).is_none());
        assert!(
            build(&src.replace(
                "use std::macros::Expr;",
                "use std::macros::Expr; struct Literal {}"
            ))
            .is_none()
        );
    }

    #[test]
    fn a_tuple_input_reaches_the_macro_and_the_runtime_reader() {
        let src = "use std::macros::Expr;
            const DATA: (bool, (u32, u32)) = (false, (32u32, 11u32));
            macro fn selected(pair: (bool, (u32, u32))) -> Expr<u32> {
                let (flag, (x, y)) = pair;
                if flag { `$x` } else { `$y` }
            }
            fn reader() -> u32 { selected!(DATA) }
            fn plain() -> (bool, (u32, u32)) { DATA }
            fn detached() -> u32 { 7u32 }";
        let record = index(&parse_direct_captures(src), src).unwrap();
        for (old, new, omitted) in [
            ("11u32", "111u32", 1),
            ("selected!(DATA)", "selected!((true, (1u32, 2u32)))", 2),
        ] {
            let text = src.replace(old, new);
            let slice = restore(&record, &text).unwrap();
            assert_eq!(slice.omitted, omitted);
            let (_, parsed) = slice.files.values().next().unwrap();
            let names = parsed
                .tree
                .root()
                .children()
                .filter_map(|n| n.child(Kind::Ident).map(|t| t.text(&text)))
                .collect::<Vec<_>>();
            assert!(names.contains(&"reader") && names.contains(&"selected"));
            assert_eq!(names.contains(&"plain"), omitted == 1);
            assert!(!names.contains(&"detached"));
        }
        for after in [
            src.replace("11u32", "detached()"),
            src.replace("11u32", "{ let v = 11u32; v }"),
            src.replace("DATA: (bool", "DATA: (u32"),
            src.replace("11u32));", "1u32)); const EXTRA: u32 = 7u32;"),
        ] {
            assert!(restore(&record, &after).is_none(), "{after}");
        }
        for ty in ["(flag: bool, u32)", "(bool, Custom)", "(bool, [u32; 2])"] {
            let text = src.replace("DATA: (bool, (u32, u32))", &format!("DATA: {ty}"));
            assert!(
                index(&parse_direct_captures(&text), &text).is_none(),
                "{ty}"
            );
        }
    }

    #[test]
    fn scalar_initializers_reach_code_and_runtime_readers_only() {
        let base = "use std::macros::{Expr, ConstArray}; const BASE: u32 = 42u32; \
            const MASK: u32 = BASE; macro fn select(n: u32) -> Expr<u32> { `$(n ^ MASK)` } \
            fn caller() -> u32 { select!(1u32) } fn plain() -> u32 { BASE } \
            fn detached() -> u32 { 7u32 }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        for (old, new, omitted) in [
            ("42u32", "52u32", 1),
            ("= BASE;", "= 2u32;", 2),
            ("select!(1u32)", "select!(3u32)", 2),
        ] {
            let text = base.replace(old, new);
            let slice = restore(&record, &text).unwrap();
            assert_eq!(slice.omitted, omitted);
            let (_, parsed) = slice.files.values().next().unwrap();
            let items: Vec<_> = parsed
                .tree
                .root()
                .children()
                .map(|n| n.text(&text))
                .collect();
            assert!(
                items.iter().any(|t| t.starts_with("fn caller")),
                "{items:?}"
            );
            assert!(items.iter().all(|t| !t.starts_with("fn detached")));
            assert_eq!(
                items.iter().any(|t| t.starts_with("fn plain")),
                omitted == 1
            );
        }
        for text in [
            base.replace("42u32", "1u32; const INJECTED: u32 = 7u32"),
            base.replace("42u32", "plain()"),
            base.replace("BASE: u32", "BASE: u16"),
            base.replace("MASK: u32", "OTHER: u32"),
        ] {
            assert!(restore(&record, &text).is_none(), "{text}");
        }
    }

    #[test]
    fn restart_through_an_ordinary_helper_stops_at_its_runtime_users() {
        let base = "use std::macros::Expr;
            const CUT: u32 = 3u32;
            fn enabled(n: u32) -> bool { n == CUT }
            macro fn selected(n: u32) -> Expr<bool> { `$(enabled(n))` }
            fn reader() -> bool { selected!(3u32) }
            fn plain(n: u32) -> bool { enabled(n) }
            fn detached() -> bool { true }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let text = base.replace("= 3u32;", "= 2u32;");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 2);
        let (_, parsed) = slice.files.values().next().unwrap();
        let names = parsed
            .tree
            .root()
            .children()
            .filter_map(|n| n.child(Kind::Ident).map(|t| t.text(&text)))
            .collect::<Vec<_>>();
        assert_eq!(names, ["CUT", "enabled", "selected", "reader"]);
    }

    #[test]
    fn a_constant_in_a_header_requires_full_rechecking_when_edited() {
        let base = "use std::macros::Expr; const N: usize = 2usize; \
            macro fn fixed() -> Expr<usize> { `$N` } \
            fn read(a: [u32; N]) -> usize { fixed!() } fn spare() -> u32 { 1u32 }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        assert!(restore(&record, &base.replace("2usize", "4usize")).is_none());
        assert!(restore(&record, &base.replace("1u32", "3u32")).is_some());
    }

    #[test]
    fn activates_transitive_calls_and_preserves_source_positions() {
        let base = "fn first() { second() } fn detached() {} fn second() {} fn edit() {} #[test] fn test_it() { edit() }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let text = base.replace("edit() {}", "edit() { // λ\n first() }");
        let slice = restore(&record, &text).unwrap();
        assert_eq!(slice.omitted, 1);
        assert_eq!(slice.lookups, 1);
        assert_eq!(slice.name_probes, 1);
        let items = slice
            .files
            .values()
            .next()
            .unwrap()
            .1
            .tree
            .root()
            .children()
            .map(|n| n.text(text.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(
            items,
            [
                "fn first() { second() }",
                "fn second() {}",
                "fn edit() { // λ\n first() }",
                "#[test] fn test_it() { edit() }"
            ]
        );
        for end in 0..record.len() {
            assert!(restore(&record[..end], &text).is_none());
        }
    }

    #[test]
    fn demand_follows_templates_and_their_definition_site_helpers() {
        let base = "use std::macros::Expr; fn helper(x:u32) -> u32 { x } \
            macro fn inner(x:Expr<u32>) -> Expr<u32> { `helper($x)` } \
            macro fn outer(x:Expr<u32>) -> Expr<u32> { `inner!($x)` } \
            fn marker() -> u32 { outer!(1u32) } fn leaf() -> u32 { 2u32 } \
            fn unrelated() -> u32 { 3u32 }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        for (expr, want) in [
            ("4u32", vec![Kind::UseItem, Kind::FnItem]),
            (
                "outer!(4u32)",
                vec![
                    Kind::UseItem,
                    Kind::FnItem,
                    Kind::MacroItem,
                    Kind::MacroItem,
                    Kind::FnItem,
                ],
            ),
            (
                "marker()",
                vec![
                    Kind::UseItem,
                    Kind::FnItem,
                    Kind::MacroItem,
                    Kind::MacroItem,
                    Kind::FnItem,
                    Kind::FnItem,
                ],
            ),
        ] {
            let text = base.replace("2u32", expr);
            let slice = restore(&record, &text).unwrap();
            let file = &slice.files.values().next().unwrap().1;
            assert_eq!(slice.omitted, 7 - want.len());
            assert!(file.tree.root().children().map(|n| n.kind()).eq(want));
        }
        // The edit rechecks marker even though nothing demands its value.
        // The old helper is no longer referenced. The unknown name must
        // reach resolution in the new body.
        let broken = base.replace("helper($x)", "missing($x)");
        let slice = restore(&record, &broken).unwrap();
        assert_eq!(slice.omitted, 3);
        let file = &slice.files.values().next().unwrap().1;
        let active = file
            .tree
            .root()
            .children()
            .map(|n| n.text(&broken))
            .collect::<Vec<_>>();
        assert_eq!(active.len(), 4);
        assert!(active[1].contains("missing($x)"));
        assert!(active[2].contains("inner!"));
        assert!(active[3].contains("marker"));
        assert!(restore(&record, &base.replace("inner(x:", "renamed(x:")).is_none());
        assert!(restore(&record, &base.replace("helper($x)` }", "$x` } fn new() {}")).is_none());
    }

    #[test]
    fn computing_helpers_are_dependencies_of_callers() {
        let base = "use std::macros::Expr; fn build(x:Expr<u32>) -> Expr<u32> { `$x` } \
            macro fn apply(x:Expr<u32>) -> Expr<u32> { let t = build(x); t } \
            fn use_it() -> u32 { apply!(1u32) } fn leaf() -> u32 { 2u32 }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let helper = restore(&record, &base.replace("`$x`", "`0u32`")).unwrap();
        assert_eq!(helper.omitted, 1);
        let caller = restore(&record, &base.replace("1u32", "3u32")).unwrap();
        assert_eq!(caller.omitted, 1);
        let leaf = restore(&record, &base.replace("2u32", "3u32")).unwrap();
        assert_eq!(leaf.omitted, 3);
    }

    #[test]
    fn pinned_template_edit_restores_users_with_original_positions_and_no_full_read() {
        let mut base = String::from(
            "use std::macros::Expr; macro fn add(e:Expr<u32>) -> Expr<u32> { `$e.wrapping_add(9u32)` }\n",
        );
        for i in 0..1024 {
            base.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
        }
        base.push_str("fn caller() -> u32 { add!(0u32) }");
        let record = index(&parse_direct_captures(&base), &base).unwrap();
        let start = base.find("9u32").unwrap();
        let edit = SourceEdit {
            base: 0,
            snapshot: None,
            path: "lib".into(),
            start,
            end: start + 1,
            text: "100".into(),
        };
        let slice =
            super::restore(open(&record).unwrap(), Some(&edit), |_| panic!("reread")).unwrap();
        assert_eq!((slice.restored, slice.omitted), (3, 1024));
        let (text, parsed) = slice.files.values().next().unwrap();
        assert!(text.contains("100u32") && text.contains("add!(0u32)"));
        assert!(!text.physical_loaded());
        let caller = parsed.tree.root().child(Kind::FnItem).unwrap();
        assert!(caller.text(text).contains("caller"));
        let written = base.replacen("9u32", "100u32", 1);
        assert_eq!(text.physical(), Some(written.as_str()));
        let disk = restore(&record, &written).unwrap();
        let (_, parsed) = disk.files.values().next().unwrap();
        assert_eq!(
            parsed.tree.root().child(Kind::FnItem).unwrap().span().start as usize,
            written.find("fn caller").unwrap()
        );
    }

    #[test]
    fn changing_code_follows_only_reverse_code_edges_and_then_runtime_inputs() {
        let base = "use std::macros::Expr;
            fn left(x:Expr<u32>) -> Expr<u32> { right(x) }
            fn right(x:Expr<u32>) -> Expr<u32> { left(x) }
            macro fn pick(x:Expr<u32>) -> Expr<u32> { left(x) }
            macro fn chain(x:Expr<u32>) -> Expr<u32> { `pick!($x)` }
            fn spare() -> u32 { 42u32 }
            fn get() -> u32 { 3u32 }
            fn first() -> u32 { pick!(get()) }
            fn second() -> u32 { chain!(2u32) }
            fn via_runtime() -> u32 { second() }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let text = base.replace("right(x) }", "`spare()` }");
        let slice = restore(&record, &text).unwrap();
        // The new body needs spare and the first caller needs get. The
        // cycle reaches both users. A runtime call of second still sees
        // the same interface and does not require its own body.
        assert_eq!(slice.omitted, 1);
        let file = &slice.files.values().next().unwrap().1;
        assert!(
            !file
                .tree
                .root()
                .children()
                .any(|n| n.text(&text).contains("via_runtime"))
        );
        // Placing pick in a new leaf does not bring back the other users.
        let leaf = restore(&record, &base.replace("42u32", "pick!(1u32)")).unwrap();
        assert_eq!(leaf.omitted, 5);
    }

    #[test]
    fn scalar_reads_cross_splices_but_stop_at_runtime_calls() {
        let base = "use std::macros::Expr;
            fn equal(x:u32) -> bool { x == 1u32 }
            fn flag(x:u32) -> bool { equal(x) }
            fn plain() -> bool { equal(3u32) }
            fn emitted() -> bool { false }
            macro fn choose(n:u32) -> Expr<bool> { `emitted() && $(flag(n))` }
            fn check() -> bool { choose!(2u32) }
            fn caller() -> bool { check() }";
        let record = index(&parse_direct_captures(base), base).unwrap();
        let slice = restore(&record, &base.replace("1u32", "2u32")).unwrap();
        // equal, flag, choose, emitted and check. Neither plain nor caller.
        assert_eq!(slice.omitted, 2);
        // Emitted code calls this function at runtime.
        let slice = restore(&record, &base.replace("false", "true")).unwrap();
        assert_eq!(slice.omitted, 6);
    }

    #[test]
    fn inline_name_answers_belong_to_one_complete_snapshot() {
        for (extra, expected) in [("", 1), ("fn local() {} ", 2)] {
            let base = format!(
                "{extra}fn unused() {{}} fn helper() {{}} fn edit() {{ let local = helper(); }}"
            );
            let record = index(&parse_direct_captures(&base), &base).unwrap();
            let edited = base.replace("= helper();", "= helper(); helper();");
            let slice = restore(&record, &edited).unwrap();
            assert_eq!(slice.lookups, 2);
            assert_eq!(slice.name_probes, 0);
            assert_eq!(slice.restored, expected + 1);
        }
    }

    #[test]
    fn offset_search_reads_only_the_selected_block() {
        let text: String = (0..8193).map(|i| format!("fn f{i}() {{}}\n")).collect();
        let data = index(&parse_direct_captures(&text), &text).unwrap();
        let key = [7; 32];
        let mut parts = archive::pack(key, &data, [0; 32]);
        let head = parts.pop().unwrap().1;
        let archive = Archive::open(key, &head, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        let index = Index::decode(archive).unwrap();
        let module = index.module(0).unwrap();
        let before = index.archive.bytes_read();
        let offset = text.find("fn f7300(").unwrap();
        assert_eq!(index.preceding_start(&module, offset), Some(7300));
        // One page for samples and at most two for the selected block.
        assert!(index.archive.bytes_read() - before <= 3 * 8192);
    }

    #[test]
    fn bucket_boundaries_preserve_all_homonyms() {
        let text: String = (0..521)
            .map(|i| format!("fn f{i}() {{ f0() }}\n"))
            .collect();
        let mut builder = Builder::default();
        for path in ["left", "right"] {
            builder.0.push((
                path.into(),
                (text.as_str().into(), parse_direct_captures(&text)),
            ));
        }
        let key = [3; 32];
        let mut parts = archive::pack(key, &builder.record(&[], None, true).unwrap(), [0; 32]);
        let head = parts.pop().unwrap().1;
        let archive = Archive::open(key, &head, None, move |id| {
            parts
                .iter()
                .find(|(k, _)| *k == id)
                .map(|(_, v)| v.clone().into())
        })
        .unwrap();
        let index = Index::decode(archive).unwrap();
        assert!(
            index.dir.inline_names.is_empty(),
            "a homonym is not a single target"
        );
        for id in 0..2 {
            let module = index.module(id).unwrap();
            for i in module.first..module.end {
                let start = index.row(i).unwrap()[0];
                assert_eq!(index.preceding_start(&module, start), Some(i));
                if start > 0 {
                    assert_eq!(index.preceding_start(&module, start - 1), Some(i - 1));
                }
            }
        }
        for i in 0..521 {
            let mut pending = BTreeSet::new();
            index
                .demand(name_key(&format!("f{i}")), &mut pending)
                .unwrap();
            assert_eq!(pending, BTreeSet::from([i, i + 521]));
        }
    }

    #[test]
    fn refuses_non_body_changes_and_global_effects() {
        let base = "fn a() {} fn b() {} fn c() {}";
        let record = index(&parse_direct_captures(base), base).unwrap();
        for next in [
            "fn a(x:u32) {} fn b() {} fn c() {}",
            "fn a() { } fn b() { } fn c() {}",
            "fn a() {} fn d() {} fn b() {} fn c() {}",
            "fn a() { fn local() {} } fn b() {} fn c() {}",
            "fn a() { [&x] |y| x } fn b() {} fn c() {}",
            "fn a() { /* } fn b() {} fn c() {}",
        ] {
            assert!(restore(&record, next).is_none(), "{next}");
        }
        for prefix in [
            "logic fn zero() -> Nat { 0 }",
            "#[cfg(test)]",
            "#[derive(Copy)] struct S {}",
            "impl T for S {}",
            "use self::other;",
            "use std::macros::*;",
            "use std::macros::{Expr, *};",
            "use std::macros::{Expr as E, Name};",
            "use std::macros::{Expr, nested::Name};",
            "use std::macros::Expr as Code;",
            "pub use std::macros::Expr;",
            "fn call(f: |u32| -> u32) {}",
            "fn make() { [&x] |y| x }",
        ] {
            let source = format!("{prefix} {base}");
            assert!(
                index(&parse_direct_captures(&source), &source).is_none(),
                "{prefix}"
            );
        }
    }
}
