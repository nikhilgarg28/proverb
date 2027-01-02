//! Resolving the names of one file against the tables of the world.
//!
//! A name is looked for, in this order: among the locals in scope (the
//! innermost first), among what the file imports, among the declarations
//! of the file's module that the file can see, among the primitive types,
//! and among the names of the prelude (`mod.prelude`). Only the first name
//! of a path is looked for this way; a later one is a member of what the
//! one before it names.

use crate::codes;
use crate::exposure::{self, Implementation, Owner, SignatureUse};
use crate::imports::{BlockImports, Lookup};
use crate::names::{self, BUILTIN, PLANNED, Standing};
use crate::package::{FileId, Item, ItemId, ItemKind, ModuleId, Vis, World, name_of};
use crate::{File, FileNames};
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Diagnostic, Kind, Node, Source, Span, diag::Invented};
use std::sync::{Arc, OnceLock};

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum LocalKind {
    Let,
    Param,
    Generic,
    /// an earlier field, in the type of a later one
    Field,
    /// a permission or proof named in a contract or bound by a call
    Held,
    /// a named result, in what the function gives
    Result,
    /// an earlier component of a tuple type, in the type of a later one
    /// (`types.tuple.dependent`)
    Component,
    /// a type or constant of the trait or implementation around
    Associated,
    /// a declaration inside a block
    Nested,
    SelfValue,
    /// a hidden type or logical value between the bars of
    /// `Any<|S: B| -> Body>`, whose bounds say which it is
    Binder,
    /// a name in a pattern's `::<..>`: a hidden type or a logical value,
    /// as types decide, so in both namespaces
    Hidden,
}

impl LocalKind {
    pub fn noun(self) -> &'static str {
        match self {
            LocalKind::Let => "local",
            LocalKind::Param => "parameter",
            LocalKind::Generic => "generic parameter",
            LocalKind::Field => "field",
            LocalKind::Held => "permission or proof",
            LocalKind::Result => "result",
            LocalKind::Component => "tuple component",
            LocalKind::Associated => "associated name",
            LocalKind::Nested => "nested declaration",
            LocalKind::SelfValue => "`self`",
            LocalKind::Binder | LocalKind::Hidden => "hidden type",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct Local {
    /// the token that declares it, in the same file
    pub decl: u32,
    pub kind: LocalKind,
    pub type_namespace: bool,
}

/// What a name refers to.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Def {
    Item(ItemId),
    /// a variant of an enum or union, or a constructor of a proposition
    Variant(ItemId, u32),
    Module(ModuleId),
    Local(Local),
    /// an entry of `names::BUILTIN`: a name of `std` declared by rule
    Builtin(u16),
    SelfType,
    /// an entry of `names::PLANNED`: a name of `std` its source does not
    /// declare yet
    Planned(u16),
    /// a later name of a path whose meaning depends on types
    Member,
    /// nothing; an error has been reported
    Unresolved,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Use {
    /// the token of the name, in the file's tree
    pub at: u32,
    pub def: Def,
}

/// The default a generic parameter declares after `=`.
fn generic_default(p: Node<'_>) -> Option<Node<'_>> {
    if !matches!(p.kind(), Kind::GenericParam | Kind::ConstParam) {
        return None;
    }
    p.children()
        .skip_while(|c| c.kind() != Kind::Eq)
        .find(|c| !c.is_token())
}

fn is_pattern(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::WildPat
            | Kind::MacroPat
            | Kind::IdentPat
            | Kind::LitPat
            | Kind::RefPat
            | Kind::TuplePat
            | Kind::PathPat
            | Kind::TupleStructPat
            | Kind::StructPat
            | Kind::RestPat
            | Kind::WitnessPat
            | Kind::BindPat
            | Kind::OrPat
            | Kind::RangePat
            | Kind::SlicePat
            | Kind::ParenPat
    )
}

fn is_name(kind: Kind) -> bool {
    matches!(kind, Kind::Ident | Kind::SelfLower | Kind::SelfUpper)
}

fn absolute_path(path: Node<'_>) -> bool {
    path.children()
        .find(|node| node.kind() != Kind::Const)
        .is_some_and(|node| node.kind() == Kind::ColonColon)
}

/// Whether a declaration binds the type namespace (`mod.names.namespace`).
pub(crate) fn is_type_like(kind: ItemKind) -> bool {
    !matches!(
        kind,
        ItemKind::Fn | ItemKind::Macro | ItemKind::Const | ItemKind::Static | ItemKind::Prop
    )
}

/// Whether a name with this meaning is in the type namespace (`ty`) or
/// the value namespace. A tuple struct is in both: a type, and its
/// constructor (`mod.names.struct`).
pub(crate) fn in_namespace(world: &World, def: Def, ty: bool) -> bool {
    match def {
        Def::Item(id) if world.item(id).constructor => true,
        Def::Builtin(i) if BUILTIN[i as usize].2 == Standing::TypeAndConstructor => true,
        Def::Local(l) if l.kind == LocalKind::Hidden => true,
        _ => type_namespace(world, def) == ty,
    }
}

/// Whether two meanings share a namespace, so that one name cannot have
/// both.
pub(crate) fn share_namespace(world: &World, a: Def, b: Def) -> bool {
    [true, false]
        .into_iter()
        .any(|ty| in_namespace(world, a, ty) && in_namespace(world, b, ty))
}

/// The namespace a meaning is in, the type namespace for a tuple struct.
pub(crate) fn type_namespace(world: &World, def: Def) -> bool {
    match def {
        Def::Item(id) => is_type_like(world.item(id).kind),
        Def::Module(_) | Def::SelfType => true,
        Def::Local(l) => l.type_namespace,
        Def::Builtin(i) => !matches!(BUILTIN[i as usize].2, Standing::Function | Standing::Value),
        Def::Planned(i) => {
            !matches!(PLANNED[i as usize].2, Standing::Function | Standing::Value)
                && !["False", "Dead"].contains(&PLANNED[i as usize].0)
        }
        _ => false,
    }
}

/// Compare many suggestions to one spelling. Every ASCII character
/// absent from the spelling costs at least one insertion or substitution.
/// Swapping neighbours cannot supply a missing character.
fn distances_from(a: &str) -> impl Fn(&str, usize) -> Option<usize> + '_ {
    let mut present = [false; 256];
    for byte in a.bytes() {
        present[byte as usize] = true;
    }
    let len = a.chars().count();
    move |b, limit| {
        if a.len() == len && b.is_ascii() {
            if len.abs_diff(b.len()) > limit {
                return None;
            }
            let mut missing = 0;
            for byte in b.bytes() {
                missing += usize::from(!present[byte as usize]);
                if missing > limit {
                    return None;
                }
            }
            return levenshtein(a.as_bytes(), b.as_bytes()).filter(|d| *d <= limit);
        }
        if len.abs_diff(b.chars().count()) > limit {
            return None;
        }
        let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
        levenshtein(&a, &b).filter(|d| *d <= limit)
    }
}

/// The edit distance of two sequences, counting a swap of two neighbours
/// as one change, as typing slips go; `None` if the second is too long for
/// the rows kept on the stack.
fn levenshtein<T: PartialEq>(a: &[T], b: &[T]) -> Option<usize> {
    const MAX: usize = 64;
    if b.len() >= MAX {
        return None;
    }
    // three rows of the table: two back, one back, this one
    let (mut a_row, mut b_row, mut c_row) = ([0usize; MAX], [0usize; MAX], [0usize; MAX]);
    let (mut back2, mut back1, mut row) = (&mut a_row, &mut b_row, &mut c_row);
    for (j, slot) in back1.iter_mut().enumerate().take(b.len() + 1) {
        *slot = j;
    }
    for i in 1..=a.len() {
        row[0] = i;
        for j in 1..=b.len() {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut best = (back1[j] + 1).min(row[j - 1] + 1).min(back1[j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(back2[j - 2] + 1);
            }
            row[j] = best;
        }
        // Rotate pointers to the rows, not all 64 cells after every character.
        std::mem::swap(&mut back2, &mut back1);
        std::mem::swap(&mut back1, &mut row);
    }
    Some(back1[b.len()])
}

/// What a file's imports bring in.
struct Imported<'w> {
    name: &'w str,
    def: Def,
    /// where the import names it
    span: Span,
}

/// A name that was not found, with every place it is used.
struct Missing<'w> {
    name: &'w str,
    spans: Vec<Span>,
    /// what was in scope at the first use that it might be a slip for
    near: Option<String>,
    /// a local of this name in the same declaration, no longer in scope
    gone: Option<Local>,
    /// a name of this text that a condition of an enclosing `if` chain
    /// binds for one branch only (`ops.match.if-let`, `ops.match.named`)
    branch: Option<Span>,
    /// the proof of a later operand of the condition the use is in
    /// (`logic.facts.flow.named`)
    later: Option<Span>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclarationSite {
    ModuleOrMember,
    Header,
    BlockHeader,
    Block,
}

/// For each item, the namespaces of its arguments, once a file has asked.
type ArgumentSpaces = [OnceLock<Arc<[bool]>>];

struct R<'w> {
    w: &'w World,
    id: FileId,
    f: &'w File,
    template_from: u32,
    template_scope: Option<&'w crate::module_macros::Scope>,
    organized: bool,
    imports: Vec<Imported<'w>>,
    blocks: Vec<BlockImports>,
    block_traits: Vec<(Span, FastSet<ItemId>)>,
    // These namespaces come from each declaration and its file's imports.
    argument_spaces: FastMap<ItemId, Arc<[bool]>>,
    qualified_argument_spaces: FastMap<(ItemId, Kind, &'w str), Arc<[bool]>>,
    /// in place of `argument_spaces`, when every file is resolved
    shared_spaces: Option<&'w ArgumentSpaces>,
    locals: Vec<(&'w str, Local)>,
    /// the locals of the declaration being resolved that are out of scope
    gone: Vec<(&'w str, Local)>,
    /// the names the conditions of the enclosing `if` and `while` chains
    /// bind, each for its own branch
    branch_names: Vec<(&'w str, Span)>,
    /// the names on the operands after the one being resolved, of each
    /// condition it is in (`logic.facts.flow.named`)
    later_names: Vec<(&'w str, Span)>,
    /// The names one condition binds so far, `if h:` and `(h: c)` alike,
    /// from where the condition began (`logic.facts.flow.named`)
    condition_names: Vec<(&'w str, Span)>,
    condition_start: Option<usize>,
    uses: Vec<Use>,
    diags: Vec<Diagnostic>,
    missing: Vec<Missing<'w>>,
    /// the names of the file's imports that were not found, other than
    /// module-level ones of an organized module: each import's error
    /// stands for its name
    failed_imports: Vec<String>,
    /// the names a glob of the module would have supplied, by glob
    glob_names: Vec<(usize, String)>,
    /// the module-level import entries this file used, by leaf (U1)
    used_imports: Vec<(u32, usize)>,
    /// each name found through a module-level import: its token and the
    /// import's leaf (`mod.spec.closed`)
    import_uses: Vec<(u32, usize)>,
    /// the block-level trait imports no name used
    trait_imports: Vec<crate::TraitImport>,
    /// inside a declaration with a syntax error, where a name may be the
    /// parser's guess: nothing is reported there
    quiet: bool,
    /// in the signature of a declaration this visible; and what to call
    /// the declaration in a message
    signature: Option<(Vis, String)>,
    signature_owner: Option<Owner>,
    foreign_signature: Option<Owner>,
    in_header: bool,
    trusted_c_imports: Vec<u32>,
    foreign_methods: Vec<u32>,
    derive_impls: Vec<u32>,
    implementation_header: bool,
    public_impls: Vec<Implementation>,
    signature_uses: Vec<SignatureUse>,
    record_signatures: bool,
    /// Re-enter an unchanged impl scope for this method only.
    selected_member: Option<u32>,
    /// whether `Self` means something here
    in_container: bool,
    /// the trait or `impl` block being resolved, whose members `Self::Name`
    /// names
    container: Option<Node<'w>>,
    /// Declaration and marker nodes of the current explicitly trusted body.
    trusted_body: Option<(u32, u32)>,
    owned_assumptions: Vec<crate::AssumptionSite>,
    member_visibility: Option<Vis>,
    field_visibility: Vec<(u32, Vis)>,
    in_block: bool,
    local_functions: Vec<u32>,
    local_constants: Vec<u32>,
    /// In a constant or a static of a block: how many of `locals` stand
    /// outside it, and what to call it.
    constant: Option<(usize, &'static str)>,
    type_namespace: bool,
}

/// The errors that concern more than one file: a name declared twice in a
/// module, and packages that use each other. Each with the file it is
/// reported in.
/// `from`: the first module not already checked, as a prefix's are.
pub(crate) fn across_files(w: &World, from: usize) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for module in &w.modules[from..] {
        let mut names: Vec<_> = module.names.iter().collect();
        names.sort_by_key(|(n, _)| n.as_str());
        for (name, ids) in names {
            for (first, later) in clashes(w, ids) {
                let (a, b) = (w.item(first), w.item(later));
                let d = Diagnostic::new(
                    codes::DECLARED_TWICE,
                    format!(
                        "`{name}` is declared twice in the module `{}`",
                        module.shown()
                    ),
                    b.name_span,
                    format!("a second {} named `{name}`", b.kind.noun()),
                );
                let first = format!("the {} declared first", a.kind.noun());
                let d = if a.file == b.file {
                    d.also(a.name_span, first)
                } else {
                    d.related(&w.file(a.file).source(), a.name_span, first)
                        .note("the files of a module share one set of names")
                };
                out.push((b.file, d));
            }
        }
    }
    out.extend(package_cycles(w));
    out.extend(named_std(w));
    out
}

/// Of the items of a module with one name, each that an earlier one clashes
/// with, after the first such one.
pub(crate) fn clashes<'a>(
    w: &'a World,
    ids: &'a [ItemId],
) -> impl Iterator<Item = (ItemId, ItemId)> + 'a {
    let clash = move |(i, &later): (usize, &ItemId)| {
        let b = w.item(later);
        // two that cannot both be seen from any one file do not clash
        let first = ids[..i].iter().copied().find(|&first| {
            let a = w.item(first);
            share_namespace(w, Def::Item(first), Def::Item(later))
                && (a.file == b.file || a.vis >= Vis::Module || b.vis >= Vis::Module)
        });
        Some((first?, later))
    };
    ids.iter().enumerate().skip(1).filter_map(clash)
}

/// The primitive types: usable in every file with no import
/// (`mod.std.builtin`).
fn primitive_types() -> impl Iterator<Item = &'static str> {
    BUILTIN
        .iter()
        .filter(|(_, m, _)| *m == "prim")
        .map(|(n, _, _)| *n)
}

/// What a name declared with no source is, as a noun.
fn standing_noun(s: Standing) -> &'static str {
    match s {
        Standing::Type => "type",
        Standing::Trait => "trait",
        Standing::Family => "permission or proposition",
        Standing::Function => "function",
        Standing::Value => "static",
        Standing::TypeAndConstructor => "type",
    }
}

/// A body written `{ .. }`: to be written (`mod.std.pending`).
pub fn to_come(block: Node<'_>) -> bool {
    let mut parts = block.children().filter(|c| !c.is_token());
    match (parts.next(), parts.next()) {
        (Some(s), None) => s
            .children()
            .find(|c| !c.is_token())
            .is_some_and(|e| e.kind() == Kind::RangeExpr && e.children().all(|c| c.is_token())),
        _ => false,
    }
}

/// `mod.std`: no package but the standard library is named `std`, and
/// none but the crate below it is named `foundation` (RFC 0082).
fn named_std(w: &World) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for (i, p) in w.packages.iter().enumerate() {
        let library = match p.name.as_str() {
            "std" => "the standard library",
            "foundation" => "the standard library's foundation crate",
            _ => continue,
        };
        if w.is_library(crate::PackageId(i as u32)) {
            continue;
        }
        // at the first declaration of the package, or the start of its first file
        let files: Vec<FileId> = (0..w.files.len() as u32)
            .map(FileId)
            .filter(|f| w.module(w.file(*f).module).package.0 as usize == i)
            .collect();
        let first_item = files.iter().find_map(|f| {
            let item = w
                .file(*f)
                .parsed
                .tree
                .root()
                .children()
                .find(|c| ItemKind::of(c.kind()).is_some())?;
            Some((*f, name_of(item).map_or(item.span(), |n| n.span())))
        });
        let Some((file, at)) = first_item.or(files.first().map(|f| (*f, Span::at(0)))) else {
            continue;
        };
        out.push((
            file,
            Diagnostic::new(
                codes::NAMED_STD,
                format!("only {library} is the package `{}`", p.name),
                at,
                format!("in a package named `{}`", p.name),
            )
            .note(format!("every package may use {library}, as `{}`; a package of the program with the same name could not be told apart from it", p.name))
            .help("give the package another name"),
        ));
    }
    out
}

/// `mod.cycles`: if a package uses another, the other does not use it.
pub(crate) fn package_cycles(w: &World) -> Vec<(FileId, Diagnostic)> {
    // for each package, the packages its imports name, with one import of each
    let n = w.packages.len();
    let mut uses: Vec<Vec<(usize, FileId, Span)>> = vec![Vec::new(); n];
    for (i, file) in w.files.iter().enumerate() {
        let from = w.module(file.module).package.0 as usize;
        for import in file.parsed.tree.root().children() {
            if import.kind() != Kind::UseItem {
                continue;
            }
            let Some(first) = import.child(Kind::Ident) else {
                continue;
            };
            if let Some(to) = w.package_named_from(file.module, first.text(&file.text))
                && to.0 as usize != from
                && !uses[from].iter().any(|(t, _, _)| *t == to.0 as usize)
            {
                uses[from].push((to.0 as usize, FileId(i as u32), first.span()));
            }
        }
    }
    // a cycle is reported once, at the import that closes it from the
    // package that comes first
    let mut out = Vec::new();
    for start in 0..n {
        let mut path = vec![start];
        if let Some(cycle) = find_cycle(&uses, start, &mut path)
            && cycle.iter().min() == Some(&start)
        {
            let (_, file, span) = uses[start]
                .iter()
                .find(|(t, _, _)| *t == cycle[1 % cycle.len()])
                .copied()
                .expect("the first step of the cycle is an import");
            let names: Vec<&str> = cycle
                .iter()
                .chain(std::iter::once(&start))
                .map(|p| w.packages[*p].name.as_str())
                .collect();
            out.push((
                file,
                Diagnostic::new(
                    codes::PACKAGE_CYCLE,
                    format!("the package `{}` uses itself through others", names[0]),
                    span,
                    "this import closes the cycle",
                )
                .note(format!("the cycle: {}", names.join(" uses ")))
                .note("the modules of one package may use each other freely; packages may not"),
            ));
        }
    }
    out
}

/// A path from `path[0]` back to itself, if there is one, as the packages
/// on it in order.
fn find_cycle(
    uses: &[Vec<(usize, FileId, Span)>],
    start: usize,
    path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    let at = *path.last().expect("a path has a start");
    for (to, _, _) in &uses[at] {
        if *to == start {
            return Some(path.clone());
        }
        if !path.contains(to) {
            path.push(*to);
            if let Some(found) = find_cycle(uses, start, path) {
                return Some(found);
            }
            path.pop();
        }
    }
    None
}

/// What the paths of a file's derive lists name, read through the file's
/// imports and its module alone: no other declaration of the file is
/// resolved, so a file whose derives generate nothing costs little.
pub(crate) fn derive_paths<'w>(w: &'w World, id: FileId, paths: &[Node<'w>]) -> Vec<Def> {
    derive_names(w, id, paths, true)
}

pub(crate) fn derive_names<'w>(
    w: &'w World,
    id: FileId,
    paths: &[Node<'w>],
    types: bool,
) -> Vec<Def> {
    let root = w.file(id).parsed.tree.root();
    let mut r = R::new(w, id);
    for import in root.children().filter(|c| c.kind() == Kind::UseItem) {
        r.import(import);
    }
    paths
        .iter()
        .map(|&n| {
            r.type_namespace = types;
            r.path_type(n)
        })
        .collect()
}

/// What `file` finds in one function of the file, or in one member of the
/// declaration `owner`. The names of the file's other declarations must not
/// have changed since the whole file was resolved.
pub(crate) fn function(w: &World, id: FileId, owner: u32, node: u32) -> FileNames {
    let mut r = R::new(w, id);
    // Exposure was checked on the identical headers. Recreate the
    // receiver, generic and associated namespaces before entering a method.
    r.record_signatures = false;
    r.selected_member = (owner != node).then_some(node);
    let tree = &w.file(id).parsed.tree;
    r.top(tree.node(owner), DeclarationSite::ModuleOrMember);
    let mut names = r.finish();
    let node = tree.node(node);
    let nodes = node.index()..node.end_index();
    names.uses.edit().retain(|u| nodes.contains(&u.at));
    names.local_functions.retain(|at| nodes.contains(at));
    names.local_constants.retain(|at| nodes.contains(at));
    names
        .owned_assumptions
        .retain(|a| nodes.contains(&a.expression));
    names.trusted_c_imports.retain(|at| nodes.contains(at));
    names.used_imports.retain(|(at, _)| nodes.contains(at));
    names.import_uses.retain(|(at, _)| nodes.contains(at));
    let inside = |span: Span| node.span().start <= span.start && span.end <= node.span().end;
    names.diags.retain(|d| inside(d.primary.span));
    names.block_traits.retain(|(block, _)| inside(*block));
    (names.trait_imports).retain(|import| import.within.is_some_and(inside));
    names
}

/// Files outside the organized module index need a local import table.
/// Retain that table only for this batch. Each signature gets fresh locals.
#[derive(Default)]
pub(crate) struct SignatureImports<'w>(FastMap<FileId, Vec<Imported<'w>>>);

/// Resolve just the signature a declaration generator consumes. In
/// particular the function's runtime body is never walked here.
pub(crate) fn signature_bindings<'w>(
    w: &'w World,
    id: FileId,
    signature: &[Node<'w>],
    imports: &mut SignatureImports<'w>,
    work: &mut crate::package::FunctionInputWork,
) -> crate::Uses {
    let mut r = R::new(w, id);
    work.signatures += 1;
    if !r.organized {
        if let Some(previous) = imports.0.get_mut(&id) {
            r.imports = std::mem::take(previous);
        } else {
            work.files_scanned += 1;
            for node in r.f.parsed.tree.root().children() {
                work.items_visited += 1;
                if node.kind() == Kind::UseItem {
                    r.import(node);
                }
            }
        }
    }
    let mut results = Vec::new();
    for &c in signature {
        match c.kind() {
            Kind::Generics => r.generics(c),
            Kind::Params => r.params(c, LocalKind::Param),
            Kind::Ret => r.result_names(c, &mut results),
            Kind::Needs => r.contract(c),
            Kind::Gives => r.gives(c, &results),
            _ => {}
        }
    }
    if !r.organized {
        imports.0.insert(id, r.imports);
    }
    r.uses.sort_by_key(|u| u.at);
    r.uses.into()
}

/// Resolve only the names needed before installing module headers.
/// The ordinary pass below owns diagnostics and import use accounting.
pub(crate) fn module_bindings(w: &World, id: FileId) -> crate::Uses {
    let mut r = R::new(w, id);
    let root = w.file(id).parsed.tree.root();
    if !r.organized {
        for import in root.children().filter(|c| c.kind() == Kind::UseItem) {
            r.import(import);
        }
    }
    for item in root.children() {
        match item.kind() {
            Kind::MacroItem if crate::module_macros::candidate(item, &w.file(id).text) => {
                r.top(item, DeclarationSite::ModuleOrMember)
            }
            Kind::MacroInvocation => r.children(item),
            Kind::StructItem if item.child(Kind::Bounds).is_some() => {
                // Bind observed field types in the subject scope. A type
                // parameter named like a primitive is still a parameter.
                r.top(item, DeclarationSite::ModuleOrMember);
            }
            Kind::EnumItem => {
                if let Some(list) = item.child(Kind::Bounds) {
                    r.derive_list(list);
                }
            }
            _ => {}
        }
    }
    r.uses.sort_by_key(|u| u.at);
    r.uses.into()
}

/// Resolve a file, with what `spaces` shares between them all if they are.
pub(crate) fn file(w: &World, id: FileId, spaces: Option<&ArgumentSpaces>) -> FileNames {
    let f = w.file(id);
    let mut r = R::new(w, id);
    r.shared_spaces = spaces;
    // about one node in eight is a name
    r.uses.reserve(f.parsed.tree.len() / 8);
    let root = f.parsed.tree.root();
    for import in root.children().filter(|c| c.kind() == Kind::UseItem) {
        r.import(import);
    }
    for item in root.children() {
        r.top(item, DeclarationSite::ModuleOrMember);
    }
    r.finish()
}

impl<'w> R<'w> {
    fn finish(mut self) -> FileNames {
        self.report_missing();
        self.uses.sort_by_key(|u| u.at);
        self.local_functions.sort_unstable();
        self.local_constants.sort_unstable();
        FileNames {
            local_functions: self.local_functions,
            local_constants: self.local_constants,
            owned_assumptions: self.owned_assumptions,
            trusted_c_imports: self.trusted_c_imports,
            block_traits: self.block_traits,
            signature_uses: self.signature_uses,
            public_impls: self.public_impls,
            foreign_methods: self.foreign_methods,
            derive_impls: self.derive_impls,
            uses: self.uses.into(),
            diags: self.diags,
            glob_names: self.glob_names,
            used_imports: self.used_imports,
            import_uses: self.import_uses,
            trait_imports: self.trait_imports,
        }
    }

    fn new(w: &'w World, id: FileId) -> Self {
        let f = w.file(id);
        let module = f.module;
        let organized = w.organized_modules.contains_key(&module);
        let record_signatures = organized && w.edges(w.module(module).package).is_some();
        let template_scope = w.module_scopes.get(&id);
        Self {
            w,
            id,
            f,
            template_from: template_scope.map_or(u32::MAX, |s| f.text.len() as u32 - s.len),
            template_scope,
            organized,
            imports: Vec::new(),
            blocks: Vec::new(),
            block_traits: Vec::new(),
            argument_spaces: FastMap::default(),
            qualified_argument_spaces: FastMap::default(),
            shared_spaces: None,
            locals: Vec::new(),
            gone: Vec::new(),
            branch_names: Vec::new(),
            later_names: Vec::new(),
            condition_names: Vec::new(),
            condition_start: None,
            uses: Vec::new(),
            diags: Vec::new(),
            missing: Vec::new(),
            failed_imports: Vec::new(),
            glob_names: Vec::new(),
            used_imports: Vec::new(),
            import_uses: Vec::new(),
            trait_imports: Vec::new(),
            quiet: false,
            signature: None,
            signature_owner: None,
            foreign_signature: None,
            in_header: false,
            trusted_c_imports: Vec::new(),
            foreign_methods: Vec::new(),
            derive_impls: Vec::new(),
            implementation_header: false,
            public_impls: Vec::new(),
            signature_uses: Vec::new(),
            record_signatures,
            selected_member: None,
            in_container: false,
            container: None,
            trusted_body: None,
            owned_assumptions: Vec::new(),
            member_visibility: None,
            field_visibility: Vec::new(),
            in_block: false,
            local_functions: Vec::new(),
            local_constants: Vec::new(),
            constant: None,
            type_namespace: false,
        }
    }

    fn imported_file(w: &'w World, id: FileId) -> Self {
        let mut r = Self::new(w, id);
        for n in r.f.parsed.tree.root().children() {
            if n.kind() == Kind::UseItem {
                r.import(n);
            }
        }
        r
    }

    /// Follow source type aliases without replacing their defining identity
    /// with that of the file importing them. Cycles are diagnosed by types.
    fn canonical(&self, mut def: Def) -> Def {
        let mut seen = Vec::new();
        while let Def::Item(id) = def {
            let item = self.w.item(id);
            if item.kind != ItemKind::Type || seen.contains(&id) {
                break;
            }
            seen.push(id);
            let tree = &self.w.file(item.file).parsed.tree;
            let Some(target) = tree.node(item.node).child(Kind::PathType) else {
                break;
            };
            let mut r = Self::imported_file(self.w, item.file);
            r.type_namespace = true;
            def = r.path(&r.segments(target), absolute_path(target));
        }
        def
    }

    /// A bound by a trait introduces a type parameter; a bound by
    /// a logical type introduces a value. Look at identity, not its alias.
    fn generic_type(&mut self, p: Node<'w>) -> bool {
        if p.kind() == Kind::ConstParam {
            return false;
        }
        let Some(bounds) = p.child(Kind::Bounds) else {
            return true;
        };
        !bounds.children().any(Node::is_type_bound) && self.bounds_name_type(bound_paths(bounds))
    }

    /// Whether a parameter with bounds whose paths are `paths` is a type:
    /// unless one of them is a logical type, which makes it a value.
    fn bounds_name_type(&mut self, paths: impl Iterator<Item = Node<'w>>) -> bool {
        for path in paths {
            let save = (
                self.uses.len(),
                self.diags.len(),
                self.missing.len(),
                self.type_namespace,
            );
            self.type_namespace = true;
            let def = self.path(&self.segments(path), absolute_path(path));
            self.uses.truncate(save.0);
            self.diags.truncate(save.1);
            self.missing.truncate(save.2);
            self.type_namespace = save.3;
            let logical = match self.canonical(def) {
                Def::Builtin(i) => {
                    ["Nat", "Int", "Prop", "Set", "Snap"].contains(&BUILTIN[i as usize].0)
                }
                Def::Planned(i) => ["Lifetime", "AllocId", "Addr", "Asset", "Bool"]
                    .contains(&PLANNED[i as usize].0),
                Def::Local(l) => l.kind == LocalKind::Generic,
                // `Self`, or `Self::Key` or `T::Key`, an associated type:
                // never a trait, so a parameter it bounds is a value of it
                Def::SelfType | Def::Member => true,
                Def::Item(id) => {
                    let it = self.w.item(id);
                    if it.kind == ItemKind::Interface {
                        continue;
                    }
                    // an open struct's classes are written in its spec
                    let (file, node) = self.w.attributed(id);
                    let decl = self.w.file(file).parsed.tree.node(node);
                    crate::package::is_perm_record(decl) || decl.child(Kind::Bounds).is_some_and(|bs| {
                        let mut r = Self::imported_file(self.w, file);
                        r.type_namespace = true;
                        bs.children().flat_map(|b| b.children()).filter(|b| b.kind() == Kind::PathType)
                            .any(|p| matches!(r.path(&r.segments(p), absolute_path(p)), Def::Builtin(i) if BUILTIN[i as usize].0 == "Logical" && BUILTIN[i as usize].1 == "marker"))
                    })
                }
                _ => false,
            };
            if logical {
                return false;
            }
        }
        true
    }

    /// Whether `def` names a trait value type: the prelude's `Any`, or an
    /// alias of one.
    fn is_any(&self, def: Def) -> bool {
        is_any_builtin(self.canonical(def))
    }

    fn invalid_trait_value_argument(&mut self, head: &str, span: Span, what: &str) {
        self.error(
            Diagnostic::new(
                codes::TRAIT_VALUE_FORM,
                format!("`{head}` is written `{head}<|S: B| -> Body>`"),
                span,
                what,
            )
            .help("name each hidden type with its bounds between the bars, then give the body after `->`"),
        );
    }

    /// The one type argument of `Any` or `Some`: `<|S: B, ..| -> Body>`
    /// (`syntax.any.type`). Its names are hidden types, or logical values
    /// when a bound is a logical type, in scope in every bound and in the
    /// body.
    fn any_argument(&mut self, n: Node<'w>, head: &str) {
        let args: Vec<Node<'w>> = n.children().filter(|c| !c.is_token()).collect();
        let form = match args.as_slice() {
            [c] if c.kind() == Kind::ClosureType => *c,
            _ => {
                let what = if args.is_empty() {
                    "no type argument"
                } else if args.len() > 1 {
                    "more than one type argument"
                } else {
                    "not hidden types and a body"
                };
                self.invalid_trait_value_argument(head, n.span(), what);
                self.arguments_in(n, &[]);
                return;
            }
        };
        let params: Vec<Node<'w>> = form
            .children()
            .filter(|c| c.kind() == Kind::Param)
            .collect();
        if params.is_empty() {
            self.error(Diagnostic::new(
                codes::TRAIT_VALUE_FORM,
                format!("`{head}` names at least one hidden type"),
                form.span(),
                "no hidden type between the bars",
            ));
        }
        if form.child(Kind::Arrow).is_none() {
            self.error(
                Diagnostic::new(
                    codes::TRAIT_VALUE_FORM,
                    format!("`{head}` needs a body after `->`"),
                    form.span(),
                    "no body",
                )
                .help(format!("write the type that holds the hidden types after `->`, as in `{head}<|S: Show| -> Box<S, Malloc>>`")),
            );
        }
        let old = self.type_namespace;
        let scope = self.locals.len();
        // all the names first: a bound may mention a later hidden type
        for p in &params {
            match p.child(Kind::Ident) {
                Some(name) => {
                    self.type_namespace = true;
                    self.bind_group(scope, name, LocalKind::Binder);
                }
                None => self.error(
                    Diagnostic::new(
                        codes::TRAIT_VALUE_FORM,
                        "a hidden type is written `name: bounds`",
                        p.span(),
                        "no name",
                    )
                    .help("name it, as in `S: Show`"),
                ),
            }
        }
        for p in &params {
            if let Some(name) = p.child(Kind::Ident) {
                let ty = self.bounds_name_type(entry_bound_paths(*p));
                if let Some((_, l)) = self.locals[scope..]
                    .iter_mut()
                    .find(|(_, l)| l.decl == name.index())
                {
                    l.type_namespace = ty;
                }
            }
        }
        self.type_namespace = true;
        for c in form.children().filter(|c| !c.is_token()) {
            if c.kind() == Kind::Param {
                for part in c.children().filter(|c| !c.is_token()) {
                    self.walk(part);
                }
            } else {
                self.walk(c);
            }
        }
        self.type_namespace = old;
        self.leave(scope);
    }

    fn argument_namespaces(&mut self, def: Def) -> Arc<[bool]> {
        let Def::Item(id) = def else {
            return self.find_argument_namespaces(def).into();
        };
        if let Some(shared) = self.shared_spaces {
            let spaces = &shared[id.0 as usize];
            return spaces
                .get_or_init(|| self.find_argument_namespaces(def).into())
                .clone();
        }
        if let Some(spaces) = self.argument_spaces.get(&id) {
            return spaces.clone();
        }
        let spaces: Arc<[bool]> = self.find_argument_namespaces(def).into();
        self.argument_spaces.insert(id, spaces.clone());
        spaces
    }

    fn find_argument_namespaces(&self, def: Def) -> Vec<bool> {
        // an alias with parameters of its own takes their arguments, as
        // `Node<a>` for `type Node<a: AllocId> = Any<..>`; one without
        // passes its arguments to what it names
        let own = matches!(def, Def::Item(id) if {
            let item = self.w.item(id);
            item.kind == ItemKind::Type && {
                let tree = &self.w.file(item.file).parsed.tree;
                tree.node(item.node).child(Kind::Generics).is_some()
            }
        });
        match if own { def } else { self.canonical(def) } {
            Def::Item(id) => {
                let item = self.w.item(id);
                let node = self.w.file(item.file).parsed.tree.node(item.node);
                self.declared_argument_namespaces(item.file, None, node)
            }
            Def::Builtin(i) if ["Ptr", "Static", "Snap"].contains(&BUILTIN[i as usize].0) => {
                vec![true]
            }
            Def::Planned(i) if PLANNED[i as usize].0 == "ModelOf" => vec![true],
            Def::Planned(i) if ["Ref", "RefMut", "VecIn"].contains(&PLANNED[i as usize].0) => {
                vec![false, true]
            }
            Def::Planned(i)
                if ["Lent", "Alive", "Dead", "Allocator", "Raw", "StringIn"]
                    .contains(&PLANNED[i as usize].0) =>
            {
                vec![false]
            }
            _ => vec![],
        }
    }

    fn declared_argument_namespaces(
        &self,
        file: FileId,
        enclosing: Option<Node<'w>>,
        declaration: Node<'w>,
    ) -> Vec<bool> {
        let Some(generics) = declaration.child(Kind::Generics) else {
            return vec![];
        };
        let params = generics
            .children()
            .filter(|param| matches!(param.kind(), Kind::GenericParam | Kind::ConstParam));
        // only a bound needs the names of the declaration's own file
        let mut resolver = None;
        params
            .map(|param| {
                if param.child(Kind::Bounds).is_none() {
                    return param.kind() == Kind::GenericParam;
                }
                let resolver = resolver.get_or_insert_with(|| {
                    let mut resolver = Self::imported_file(self.w, file);
                    for group in [enclosing, Some(generics)].into_iter().flatten() {
                        for param in group.children() {
                            if let Some(name) = param.child(Kind::Ident) {
                                resolver.type_namespace = true;
                                resolver.bind(name, LocalKind::Generic);
                            }
                        }
                    }
                    resolver
                });
                resolver.generic_type(param)
            })
            .collect()
    }

    fn qualified_argument_namespaces(
        &mut self,
        interface: Def,
        member: Node<'w>,
        kind: Kind,
    ) -> Arc<[bool]> {
        let Def::Item(id) = self.canonical(interface) else {
            return Arc::default();
        };
        let name = self.text(member);
        let key = (id, kind, name);
        if let Some(spaces) = self.qualified_argument_spaces.get(&key) {
            return spaces.clone();
        }
        let item = self.w.item(id);
        let file = self.w.file(item.file);
        let declaration = file.parsed.tree.node(item.node);
        let spaces = declaration
            .child(Kind::ItemList)
            .filter(|_| item.kind == ItemKind::Interface)
            .and_then(|items| {
                items.children().find(|member| {
                    member.kind() == kind
                        && member
                            .child(Kind::Ident)
                            .is_some_and(|ident| ident.text(&file.text) == name)
                })
            })
            .map(|member| {
                self.declared_argument_namespaces(
                    item.file,
                    declaration.child(Kind::Generics),
                    member,
                )
            })
            .unwrap_or_default();
        let spaces: Arc<[bool]> = spaces.into();
        self.qualified_argument_spaces.insert(key, spaces.clone());
        spaces
    }

    /// The namespaces of the arguments of `Self::Name<..>` inside a trait
    /// or `impl` block that declares the associated type `Name`: those of
    /// its own parameters, which may be logical (`Self::Bound<p>`).
    fn own_member_namespaces(
        &self,
        path: Node<'w>,
        seg: Node<'w>,
        target: Def,
    ) -> Option<Vec<bool>> {
        let container = self.container?;
        let segs: Vec<_> = path
            .children()
            .filter(|c| c.kind() == Kind::PathSeg)
            .collect();
        let first = segs.first()?.children().find(|c| is_name(c.kind()))?;
        if target != Def::Member
            || segs.len() != 2
            || segs[1].index() != seg.index()
            || first.kind() != Kind::SelfUpper
        {
            return None;
        }
        let name = self.text(seg.children().find(|c| is_name(c.kind()))?);
        let member = container.child(Kind::ItemList)?.children().find(|m| {
            m.kind() == Kind::TypeItem && m.child(Kind::Ident).is_some_and(|i| self.text(i) == name)
        })?;
        Some(self.declared_argument_namespaces(self.id, container.child(Kind::Generics), member))
    }

    fn arguments(&mut self, n: Node<'w>, def: Def) {
        if matches!(def, Def::Item(id) if self.w.is_lang(id, "macros.some")) {
            self.any_argument(n, "Some");
            return;
        }
        if let Def::Builtin(i) = def {
            let (head, module, _) = BUILTIN[i as usize];
            if matches!((head, module), names::ANY | names::SOME) {
                self.any_argument(n, head);
                return;
            }
        }
        let spaces = self.argument_namespaces(def);
        self.arguments_in(n, &spaces);
    }

    /// Whether `arg` is one name that is a value and no type: the argument
    /// of a member only types can find (`guard.exit<k>()`), so whether it
    /// takes a type or a logical value is not known here
    /// (`types.param.index`).
    fn names_only_a_value(&self, arg: Node<'w>) -> bool {
        let [name] = self.segments(arg)[..] else {
            return false;
        };
        let name = self.text(name);
        self.existing(name, true).is_none() && self.existing(name, false).is_some()
    }

    fn arguments_in(&mut self, n: Node<'w>, spaces: &[bool]) {
        for (i, arg) in n.children().filter(|n| !n.is_token()).enumerate() {
            if arg.kind() == Kind::PathType {
                let old = self.type_namespace;
                self.type_namespace = match spaces.get(i) {
                    Some(&space) => space,
                    None => !self.names_only_a_value(arg),
                };
                self.path_type(arg);
                self.type_namespace = old;
            } else {
                self.walk(arg);
            }
        }
    }

    fn proposition(&self, d: Def) -> bool {
        match d {
            Def::Item(i) => self.w.item(i).kind == ItemKind::Prop,
            Def::Planned(i) => ["False", "Dead"].contains(&PLANNED[i as usize].0),
            _ => false,
        }
    }

    /// The constant or static that a name declared in a block stands for.
    fn local_item(&self, l: &Local) -> Option<ItemId> {
        let nested = l.kind == LocalKind::Nested;
        nested.then(|| self.w.local_items.get(&(self.id, l.decl)).copied())?
    }

    fn lexical_lookup(&self, name: &str, ty: bool) -> Lookup {
        let local = |slice: &[(&str, Local)]| {
            slice
                .iter()
                .rev()
                .find(|(n, l)| {
                    *n == name && (l.type_namespace == ty || l.kind == LocalKind::Hidden)
                })
                .map(|(_, l)| self.local_item(l).map_or(Def::Local(*l), Def::Item))
        };
        let mut end = self.locals.len();
        for block in self.blocks.iter().rev() {
            if let Some(def) = local(&self.locals[block.locals_start..end]) {
                return Lookup::Found(def);
            }
            let imported = block.lookup(name, ty);
            if imported != Lookup::Missing {
                return imported;
            }
            end = block.locals_start;
        }
        local(&self.locals[..end]).map_or(Lookup::Missing, Lookup::Found)
    }

    fn existing(&self, name: &str, ty: bool) -> Option<Def> {
        let lexical = match self.lexical_lookup(name, ty) {
            Lookup::Found(def) => Some(def),
            Lookup::Ambiguous => Some(Def::Unresolved),
            Lookup::Missing => None,
        };
        lexical
            .or_else(|| {
                self.imports
                    .iter()
                    .find(|i| i.name == name && self.in_namespace(i.def, ty))
                    .map(|i| i.def)
            })
            .or_else(|| {
                if !self.organized {
                    return None;
                }
                match self.w.imports.lookup(
                    self.w,
                    self.f.module,
                    name,
                    ty,
                    self.id,
                    &mut Vec::new(),
                ) {
                    Lookup::Found(def) => Some(def),
                    Lookup::Ambiguous => Some(Def::Unresolved),
                    Lookup::Missing => None,
                }
            })
            .or_else(|| {
                self.w
                    .module(self.f.module)
                    .names
                    .get(name)
                    .and_then(|ids| {
                        ids.iter().find(|id| {
                            self.in_namespace(Def::Item(**id), ty)
                                && self.w.visible(self.w.item(**id), self.id)
                        })
                    })
                    .map(|id| Def::Item(*id))
            })
            .or_else(|| self.w.prelude_name(name, ty))
    }

    fn in_namespace(&self, def: Def, ty: bool) -> bool {
        in_namespace(self.w, def, ty)
    }

    fn text(&self, n: Node<'w>) -> &'w str {
        n.text(&self.f.text)
    }

    fn error(&mut self, d: Diagnostic) {
        if !self.quiet {
            self.diags.push(d);
        }
    }

    fn used(&mut self, at: Node<'w>, def: Def) {
        self.uses.push(Use {
            at: at.index(),
            def,
        });
    }

    /// An entry of a capture list: a single name is a local's if there is
    /// one, and any other entry is a type (`fn.capture.entry`).
    fn captured(&mut self, entry: Node<'w>) {
        // what `mut` changes has a name
        let changed = (entry.child(Kind::Mut)).filter(|_| entry.child(Kind::Amp).is_none());
        if let Some(name) = entry.captured_name() {
            let local = |r: &Self| {
                let found = r.lexical_lookup(r.text(name), false);
                matches!(found, Lookup::Found(Def::Local(_)))
            };
            if changed.is_some() || name.kind() == Kind::SelfLower || local(self) {
                let def = self.lookup(name);
                self.used(name, def);
                return;
            }
        }
        let Some(ty) = entry.children().find(|c| c.kind().is_type_node()) else {
            return;
        };
        if let Some(mode) = changed {
            self.error(
                Diagnostic::new(
                    codes::UNRESOLVED,
                    "`mut` before a type in a capture list",
                    mode.span(),
                    "only a local can be captured with `mut`",
                )
                .help("write `&mut` to borrow a value of this type exclusively"),
            );
        }
        self.walk(ty);
    }

    fn source_of(&self, item: &'w Item) -> Source<'w> {
        let f = self.w.file(item.file);
        f.source()
    }

    /// Point at a declaration, which may be in another file.
    fn at_declaration(&self, d: Diagnostic, item: &'w Item, label: String) -> Diagnostic {
        if item.file == self.id {
            d.also(item.name_span, label)
        } else {
            d.related(&self.source_of(item), item.name_span, label)
        }
    }

    // ---- imports -------------------------------------------------------

    /// `import a::b::c;`, `.. as x;`, `..::{A, B};` (`mod.use`).
    fn import(&mut self, n: Node<'w>) {
        if n.has_error() || self.organized {
            return;
        }
        let mut path: Vec<Node<'w>> = Vec::new();
        let mut alias = None;
        let mut after_as = false;
        for c in n.children() {
            match c.kind() {
                Kind::As => after_as = true,
                Kind::Ident if after_as => alias = Some(c),
                Kind::Ident => path.push(c),
                _ => {}
            }
        }
        let Some(first) = path.first().copied() else {
            return;
        };
        let Some(package) = self.w.package_named_from(self.f.module, self.text(first)) else {
            // the program's own packages, then the standard library, which
            // is loaded first
            let mut known: Vec<(bool, String)> = self
                .w
                .packages
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    (
                        self.w.is_library(crate::PackageId(i as u32)),
                        format!("`{}`", p.name),
                    )
                })
                .collect();
            known.sort_by_key(|(standard, _)| *standard);
            let known: Vec<String> = known.into_iter().map(|(_, name)| name).collect();
            self.error(
                Diagnostic::new(
                    codes::BAD_IMPORT,
                    format!("there is no package `{}`", self.text(first)),
                    first.span(),
                    "not a package",
                )
                .note("a path in an import begins with the name of a package; the package a file belongs to is named like any other")
                .note(format!("the packages here are {}", known.join(", "))),
            );
            return;
        };
        let mut module = self.w.packages[package.0 as usize].root;
        self.used(first, Def::Module(module));
        let list = n.child(Kind::ImportList);
        if let (Some(_), Some(a)) = (list, alias) {
            self.error(
                Diagnostic::new(
                    codes::BAD_IMPORT,
                    "an alias after a whole import list is not allowed",
                    a.span(),
                    "this alias does not select one name",
                )
                .help("put `as` after an entry inside the braces, or import the module separately"),
            );
            return;
        }
        let count = if list.is_some() {
            path.len()
        } else {
            path.len() - 1
        };
        for seg in path.iter().take(count).skip(1) {
            match self.w.module(module).children.get(self.text(*seg)) {
                Some(&child) if self.w.module_visible(child, self.f.module) => {
                    module = child;
                    self.used(*seg, Def::Module(module));
                }
                _ => {
                    self.error(
                        Diagnostic::new(
                            codes::BAD_IMPORT,
                            format!(
                                "the module `{}` has no module `{}` inside it",
                                self.w.module(module).shown(),
                                self.text(*seg)
                            ),
                            seg.span(),
                            "not a directory of the package",
                        )
                        .help("use the directory path of the module"),
                    );
                    return;
                }
            }
        }
        if let Some(list) = list {
            let mut entries = list.children().peekable();
            while let Some(name) = entries.next() {
                if name.kind() != Kind::Ident {
                    continue;
                }
                let target = if entries.peek().is_some_and(|t| t.kind() == Kind::As) {
                    entries.next();
                    entries.next().unwrap_or(name)
                } else {
                    name
                };
                self.import_target(module, name, target);
            }
        } else if path.len() == 1 {
            self.bring_in(alias.unwrap_or(first), Def::Module(module));
        } else {
            let last = *path.last().unwrap();
            self.import_target(module, last, alias.unwrap_or(last));
        }
    }

    /// Import every visible binding of the selected name, preserving identity.
    fn import_target(&mut self, module: ModuleId, name: Node<'w>, target: Node<'w>) {
        let m = self.w.module(module);
        let text = self.text(name);
        let declarations = m.names.get(text);
        // Preserve the order in which the type and value imports are recorded.
        let mut definitions = [None, None];
        for &id in declarations.into_iter().flatten() {
            let item = self.w.item(id);
            if !self.w.visible(item, self.id) {
                continue;
            }
            for (slot, ty) in definitions.iter_mut().zip([true, false]) {
                if slot.is_none() && self.in_namespace(Def::Item(id), ty) {
                    *slot = Some(Def::Item(id));
                }
            }
        }
        if definitions[0].is_none()
            && let Some(&child) = m.children.get(text)
            && self.w.module_visible(child, self.f.module)
        {
            definitions[0] = Some(Def::Module(child));
        }
        // a standard crate's re-export (RFC 0085 `mod.foundation.basics`)
        if let Some(&definition) = self.w.reexports.get(&(module, text.to_string())) {
            for (slot, ty) in definitions.iter_mut().zip([true, false]) {
                if self.in_namespace(definition, ty) {
                    slot.get_or_insert(definition);
                }
            }
        }
        if definitions.iter().any(Option::is_none)
            && let Some(definition) = self.w.std_by_rule(module, text)
        {
            for (slot, ty) in definitions.iter_mut().zip([true, false]) {
                if self.in_namespace(definition, ty) {
                    slot.get_or_insert(definition);
                }
            }
        }
        if definitions.iter().all(Option::is_none) {
            if let Some(&id) = declarations.and_then(|ids| ids.first()) {
                self.not_visible(name, self.w.item(id));
                definitions[0] = Some(Def::Item(id));
            } else {
                let old = self.type_namespace;
                self.type_namespace = false;
                if self.member_of_module(module, name) == Def::Unresolved {
                    // the import's error stands for the name it would bind
                    self.failed_imports.push(self.text(target).to_owned());
                }
                self.type_namespace = old;
                return;
            }
        }
        let [first, second] = definitions;
        for definition in first
            .into_iter()
            .chain(second.filter(|d| Some(*d) != first))
        {
            self.used(name, definition);
            if name.index() != target.index()
                && crate::imports::renamed_expression(self.w, definition, self.text(target))
            {
                self.error(crate::imports::expression_alias_error(target.span()));
                continue;
            }
            self.bring_in(target, definition);
        }
    }

    /// Add a name to what the file imports, unless it is taken
    /// (`mod.use.clash`).
    fn bring_in(&mut self, name: Node<'w>, def: Def) {
        let text = self.text(name);
        if let Some(earlier) = self
            .imports
            .iter()
            .find(|i| i.name == text && share_namespace(self.w, i.def, def))
        {
            let span = earlier.span;
            self.error(
                Diagnostic::new(
                    codes::IMPORT_CLASH,
                    format!("`{text}` is imported twice"),
                    name.span(),
                    "a second import of the name",
                )
                .also(span, "the first")
                .help("give one of the modules another name with `as`, or use the name through its module"),
            );
            return;
        }
        let here = self.w.module(self.f.module);
        let declared = here.names.get(text).into_iter().flatten().find(|id| {
            self.w.visible(self.w.item(**id), self.id)
                && share_namespace(self.w, Def::Item(**id), def)
        });
        if let Some(item) = declared.map(|id| self.w.item(*id)) {
            let d = Diagnostic::new(
                codes::IMPORT_CLASH,
                format!(
                    "the import of `{text}` clashes with the {} `{text}` of this module",
                    item.kind.noun()
                ),
                name.span(),
                "already a name of the module",
            );
            let d = self
                .at_declaration(d, item, "declared here".to_string())
                .help("give the import another name with `as`, or use the name through its module");
            self.error(d);
            return;
        }
        self.imports.push(Imported {
            name: text,
            def,
            span: name.span(),
        });
    }

    /// `name` as a declaration of `module`, used from this file.
    fn member_of_module(&mut self, module: ModuleId, name: Node<'w>) -> Def {
        if self.organized
            && let Some(def) = self.indexed_name(module, name)
        {
            self.used(name, def);
            return def;
        }
        let text = self.text(name);
        let m = self.w.module(module);
        let mut ids = m
            .names
            .get(text)
            .into_iter()
            .flatten()
            .copied()
            .filter(|id| self.in_namespace(Def::Item(*id), self.type_namespace));
        let Some(first) = ids.next() else {
            if self.type_namespace
                && let Some(&child) = m.children.get(text)
            {
                if !self.w.module_visible(child, self.f.module) {
                    self.error(Diagnostic::new(
                        codes::NOT_VISIBLE,
                        format!("module `{text}` is private"),
                        name.span(),
                        "this module binding is not visible here",
                    ));
                    self.used(name, Def::Unresolved);
                    return Def::Unresolved;
                }
                self.used(name, Def::Module(child));
                return Def::Module(child);
            }
            if let Some(def) = self.w.std_by_rule(module, text)
                && self.in_namespace(def, self.type_namespace)
            {
                self.used(name, def);
                return def;
            }
            // a standard crate's re-export (RFC 0085 `mod.foundation.basics`)
            if let Some(&def) = self.w.reexports.get(&(module, text.to_string()))
                && self.in_namespace(def, self.type_namespace)
            {
                self.used(name, def);
                return def;
            }
            let near = self.nearest(text, m.names.keys().map(String::as_str));
            let mut d = Diagnostic::new(
                codes::UNRESOLVED,
                format!("the module `{}` declares no `{text}`", m.shown()),
                name.span(),
                "not found in the module",
            );
            if let Some(near) = near {
                d = d.fix(format!("it declares `{near}`"), name.span(), near);
            }
            self.error(d);
            self.used(name, Def::Unresolved);
            return Def::Unresolved;
        };
        let seen = std::iter::once(first)
            .chain(ids)
            .find(|id| self.w.visible(self.w.item(*id), self.id));
        let id = seen.unwrap_or(first);
        if seen.is_none() {
            self.not_visible(name, self.w.item(id));
        }
        self.used(name, Def::Item(id));
        Def::Item(id)
    }

    fn not_visible(&mut self, at: Node<'w>, item: &'w Item) {
        let here = self.w.module(self.f.module);
        let there = self.w.module(item.module);
        // the narrowest visibility that would reach this file
        let needed = if item.module == self.f.module {
            Vis::Module
        } else if there.package == here.package {
            Vis::Package
        } else {
            Vis::Public
        };
        let d = Diagnostic::new(
            codes::NOT_VISIBLE,
            format!(
                "the {} `{}` is visible only in {}",
                item.kind.noun(),
                item.name,
                self.w.visibility_reach(item.vis, item.file)
            ),
            at.span(),
            format!("`{}` is not visible here", item.name),
        );
        let label = match item.vis {
            Vis::File if self.w.organized_modules.contains_key(&item.module) => {
                "declared private to its module and descendants".into()
            }
            Vis::File => "declared with no visibility, so for its file alone".to_string(),
            v => format!("declared {}", self.w.visibility_written(v, item.file)),
        };
        let d = self.at_declaration(d, item, label).help(format!(
            "to use it here, declare it {}",
            self.w.visibility_written(needed, item.file)
        ));
        self.error(d);
    }

    // ---- looking a name up ---------------------------------------------

    /// The names in scope that `name` could be a slip for.
    fn nearest<'a>(&self, name: &str, among: impl Iterator<Item = &'a str>) -> Option<String> {
        // a short name is one change away from too many others
        let len = name.chars().count();
        if len < 4 {
            return None;
        }
        let limit = len / 3;
        let distance = distances_from(name);
        among
            .filter(|c| *c != name && c.len() > 3 && (c.is_ascii() || c.chars().count() > 3))
            .filter_map(|c| distance(c, limit).map(|d| (d, c)))
            .min()
            .map(|(_, c)| c.to_string())
    }

    /// The names outside the locals that `name` could be a slip for.
    fn nearest_outer(&self, name: &str) -> Option<String> {
        let here = self.w.module(self.f.module);
        self.nearest(
            name,
            self.imports
                .iter()
                .map(|i| i.name)
                .chain(
                    here.names
                        .iter()
                        .filter(|(_, ids)| {
                            ids.iter()
                                .any(|id| self.w.visible(self.w.item(*id), self.id))
                        })
                        .map(|(n, _)| n.as_str()),
                )
                .chain(primitive_types().map(|n| -> &str { n }))
                .chain(self.w.prelude.keys().map(|n| -> &str { n })),
        )
    }

    fn indexed_name(&mut self, module: ModuleId, name: Node<'w>) -> Option<Def> {
        let mut used = Vec::new();
        let lookup = self.w.imports.lookup(
            self.w,
            module,
            self.text(name),
            self.type_namespace,
            self.id,
            &mut used,
        );
        let used = used.into_iter().map(|origin| (name.index(), origin));
        self.used_imports.extend(used.clone());
        self.import_uses.extend(used);
        self.select_name(name, lookup)
    }

    #[inline]
    fn select_name(&mut self, name: Node<'w>, lookup: Lookup) -> Option<Def> {
        match lookup {
            Lookup::Missing => None,
            Lookup::Found(def) => Some(def),
            Lookup::Ambiguous => {
                self.error(
                    Diagnostic::new(
                        codes::UNRESOLVED,
                        format!("`{}` is ambiguous", self.text(name)),
                        name.span(),
                        "more than one declaration is imported here",
                    )
                    .help("Choose one candidate by qualifying it or giving it an explicit alias."),
                );
                Some(Def::Unresolved)
            }
        }
    }

    /// Whether a name that a constant or a static in a block uses is one that
    /// the function around it binds, which is an error (`const.local`).
    fn outside_constant(&mut self, name: Node<'w>, l: Local) -> bool {
        let Some((outside, what)) = self.constant else {
            return false;
        };
        if l.kind == LocalKind::Nested || !self.locals[..outside].iter().any(|(_, m)| *m == l) {
            return false;
        }
        let text = self.text(name);
        let noun = l.kind.noun();
        let message = match l.kind {
            LocalKind::Generic => match self.container_of(l) {
                Some(around) => format!(
                    "a {what} in a function cannot use the {noun} `{text}` of the {around} around it"
                ),
                None => format!("a {what} in a function cannot use its {noun} `{text}`"),
            },
            LocalKind::SelfValue => format!("a {what} cannot use `self`"),
            _ => format!("a {what} cannot use the {noun} `{text}`"),
        };
        let decl = self.f.parsed.tree.node(l.decl).span();
        let error = Diagnostic::new(
            codes::LOCAL_CONSTANT,
            message,
            name.span(),
            "the value of this can differ from call to call",
        )
        .also(decl, "declared here")
        .note(format!("a {what} has one value, the same at every call"));
        self.error(match l.kind {
            LocalKind::Generic => error,
            _ => error.help("use `let` for a value that a call works out"),
        });
        true
    }

    /// The trait or `impl` around, as messages say it, if a local is a
    /// parameter of that and not of the function.
    fn container_of(&self, l: Local) -> Option<&'static str> {
        let container = self.container?;
        let generics = container.child(Kind::Generics)?;
        let its = (generics.index()..generics.end_index()).contains(&l.decl);
        its.then_some(match container.kind() {
            Kind::TraitItem => "trait",
            _ => "`impl`",
        })
    }

    /// `Self` in a constant or a static of a block, where it depends on the
    /// parameters of the trait or `impl` around (`const.local`).
    fn self_of_constant(&mut self, name: Node<'w>) -> Option<Def> {
        let (_, what) = self.constant?;
        let container = self.container?;
        let label = if container.kind() == Kind::TraitItem {
            "each type that has the trait"
        } else if container.child(Kind::Generics).is_some() {
            "a type with the generic parameters of the `impl`"
        } else {
            return None;
        };
        self.error(
            Diagnostic::new(
                codes::LOCAL_CONSTANT,
                format!("a {what} in a function cannot use this `Self`"),
                name.span(),
                label,
            )
            .note(format!("a {what} has one value, the same at every call")),
        );
        Some(Def::Unresolved)
    }

    /// Outside the locals: imports, the module, built-in and standard names.
    fn lookup_outer(&mut self, name: Node<'w>, text: &str) -> Option<Def> {
        if self.organized
            && let Some(def) = self.indexed_name(self.f.module, name)
        {
            return Some(def);
        }
        if let Some(i) = self
            .imports
            .iter()
            .find(|i| i.name == text && self.in_namespace(i.def, self.type_namespace))
        {
            return Some(i.def);
        }
        if let Some(ids) = self.w.module(self.f.module).names.get(text) {
            let mut eligible = ids
                .iter()
                .copied()
                .filter(|id| self.in_namespace(Def::Item(*id), self.type_namespace));
            if let Some(first) = eligible.next() {
                let seen = std::iter::once(first)
                    .chain(eligible)
                    .find(|id| self.w.visible(self.w.item(*id), self.id));
                let id = seen.unwrap_or(first);
                if seen.is_none() {
                    self.not_visible(name, self.w.item(id));
                }
                return Some(Def::Item(id));
            }
        }
        if self.type_namespace
            && let Some(i) = names::find_in(BUILTIN, "prim", text)
        {
            return Some(Def::Builtin(i as u16));
        }
        self.w
            .prelude_name(text, self.type_namespace)
            // Foundation's macro descriptors use the builtin existential
            // binders even when a replacement std omits its any module.
            // Do not add either name to the client's prelude.
            .or_else(|| {
                if self.type_namespace
                    && self.w.foundation == Some(self.w.module(self.f.module).package)
                    && (text == names::ANY.0 || text == names::SOME.0)
                {
                    names::find_in(BUILTIN, names::ANY.1, text).map(|i| Def::Builtin(i as u16))
                } else {
                    None
                }
            })
            // A module alone is diagnosed as such; it never becomes a value.
            .or_else(|| {
                self.imports
                    .iter()
                    .find(|i| i.name == text && matches!(i.def, Def::Module(_)))
                    .map(|i| i.def)
            })
    }

    /// The first name of a path.
    fn lookup(&mut self, name: Node<'w>) -> Def {
        let text = self.text(name);
        if name.kind() == Kind::SelfUpper {
            if !self.in_container {
                self.error(
                    Diagnostic::new(
                        codes::UNRESOLVED,
                        "`Self` means nothing here",
                        name.span(),
                        "not inside a trait or an implementation",
                    )
                    .note("`Self` is the type a trait is implemented for, or the type of the `impl` block it is written in"),
                );
                return Def::Unresolved;
            }
            return self.self_of_constant(name).unwrap_or(Def::SelfType);
        }
        let lexical = self.lexical_lookup(text, self.type_namespace);
        if let Lookup::Found(Def::Local(l)) = lexical
            && self.outside_constant(name, l)
        {
            return Def::Unresolved;
        }
        if let Some(def) = self.select_name(name, lexical) {
            return def;
        }
        if name.kind() == Kind::SelfLower {
            // Free self in a fragment denotes a destination receiver.
            // Use this token as its own hole, never capture a caller local.
            // A splice operand and a written method start fresh scopes.
            if std::iter::successors(name.parent(), |n| n.parent())
                .find(|n| matches!(n.kind(), Kind::Splice | Kind::TemplateExpr | Kind::FnItem))
                .is_some_and(|n| n.kind() == Kind::TemplateExpr)
            {
                return Def::Local(Local {
                    decl: name.index(),
                    kind: LocalKind::SelfValue,
                    type_namespace: false,
                });
            }
            self.error(
                Diagnostic::new(
                    codes::UNRESOLVED,
                    "`self` means nothing here",
                    name.span(),
                    "not inside a method",
                )
                .note("`self` is the first parameter of a method: `fn area(&self) -> u32`"),
            );
            return Def::Unresolved;
        }
        if let Some(def) = self.lookup_outer(name, text) {
            // The static existential of a code descriptor carries a guest
            // witness. Ordinary Some types keep their native binders, and
            // Option constructors and user-defined names are unaffected.
            if self.type_namespace
                && let Def::Builtin(i) = def
                && (BUILTIN[i as usize].0, BUILTIN[i as usize].1) == names::SOME
                && let Some(marker) = self.w.lang_item("macros.some")
                && let Some(seg) = name.parent()
                && let Some(args) = seg
                    .child(Kind::GenericArgs)
                    .or_else(|| seg.parent()?.child(Kind::GenericArgs))
                && let Some(body) = args.child(Kind::ClosureType).and_then(|c| {
                    c.children()
                        .skip_while(|x| x.kind() != Kind::Arrow)
                        .find(|x| !x.is_token())
                })
                && body.kind() == Kind::PathType
                && let Def::Item(id) = self.probe(&self.segments(body), absolute_path(body), true)
                && (self.w.is_lang(id, "macros.field_of") || self.w.is_lang(id, "macros.expr"))
            {
                return Def::Item(marker);
            }
            return def;
        }
        // a name whose own import failed: the import's error stands for it
        let failed = self
            .w
            .imports
            .failed
            .iter()
            .any(|(file, n)| *file == self.id && n == text)
            || self.failed_imports.iter().any(|n| n == text);
        if !self.quiet && !failed {
            match self.missing.iter_mut().find(|m| m.name == text) {
                Some(m) => m.spans.push(name.span()),
                None => {
                    // the locals in scope now; what else is in scope is the
                    // same throughout the file, and is looked at only if
                    // the error needs it
                    let near = self.nearest(text, self.locals.iter().map(|(n, _)| *n));
                    let gone = self
                        .gone
                        .iter()
                        .rev()
                        .find(|(n, _)| *n == text)
                        .map(|(_, l)| *l);
                    let branch = self
                        .branch_names
                        .iter()
                        .rev()
                        .find(|(n, _)| *n == text)
                        .map(|(_, s)| *s);
                    let later = self
                        .later_names
                        .iter()
                        .rev()
                        .find(|(n, _)| *n == text)
                        .map(|(_, s)| *s);
                    self.missing.push(Missing {
                        name: text,
                        spans: vec![name.span()],
                        near,
                        gone,
                        branch,
                        later,
                    });
                }
            }
        }
        Def::Unresolved
    }

    /// One error for each name that was not found, at its first use.
    fn report_missing(&mut self) {
        for m in std::mem::take(&mut self.missing) {
            // a name a glob of this module would have supplied is named
            // in the glob's error instead (`mod.use.glob`)
            if self.organized
                && let Some(glob) = self.w.imports.globs.iter().position(|g| {
                    g.module == self.f.module
                        && g.target
                            .is_some_and(|t| self.w.imports.in_target(self.w, t, m.name, g.file))
                })
            {
                self.glob_names.push((glob, m.name.to_string()));
                continue;
            }
            if let Some(later) = m.later {
                self.error(
                    Diagnostic::new(
                        codes::UNRESOLVED,
                        format!("`{}` is not known here: it names a later part", m.name),
                        m.spans[0],
                        "not known here",
                    )
                    .also(later, "named here")
                    .note("a name on a part of a condition is a proof for the parts after it"),
                );
                continue;
            }
            if let Some(bound) = m.branch {
                let mut d = Diagnostic::new(
                    codes::UNRESOLVED,
                    format!("`{}` is not bound here", m.name),
                    m.spans[0],
                    "not bound here",
                )
                .also(bound, "bound here, for one branch only")
                .note("a name a condition binds, as in `if let p = e` or `if h: c`, is bound only in the branch that condition leads to");
                for span in m.spans.iter().skip(1).take(2) {
                    d = d.also(*span, "and here");
                }
                self.error(d);
                continue;
            }
            let mut d = Diagnostic::new(
                codes::UNRESOLVED,
                format!("nothing named `{}` is in scope", m.name),
                m.spans[0],
                "not found",
            );
            for span in m.spans.iter().skip(1).take(2) {
                d = d.also(*span, "and here");
            }
            if let Some(local) = m.gone {
                d = d.also(
                    self.f.parsed.tree.node(local.decl).span(),
                    format!(
                        "a {} `{}` is declared here, and its scope has ended",
                        local.kind.noun(),
                        m.name
                    ),
                );
            }
            if m.spans.len() > 3 {
                d = d.note(format!("it is used {} times in this file", m.spans.len()));
            }
            // a declaration of that name somewhere this file could import from
            let same_name = || {
                self.w
                    .by_name
                    .get(m.name)
                    .into_iter()
                    .flatten()
                    .map(|id| self.w.item(*id))
                    .filter(|item| item.module != self.f.module)
            };
            // One that an import can reach: another package's only through
            // modules that it exports. `foundation` is what std is made of,
            // so a name that std has too is meant from there.
            let here = self.w.module(self.f.module).package;
            let elsewhere = same_name()
                .filter(|item| {
                    self.w.visible(item, self.id)
                        && (self.w.module(item.module).package == here
                            || self.w.exported_module(item.module))
                })
                .min_by_key(|item| self.w.module(item.module).path[0] == "foundation");
            let hidden = same_name().find(|item| !self.w.visible(item, self.id));
            if m.gone.is_some() {
                // the declaration that is out of scope is the likely intent
            } else if let Some(item) = elsewhere {
                let module = self.w.module(item.module).shown();
                let first = self
                    .f
                    .parsed
                    .tree
                    .root()
                    .children()
                    .next()
                    .map_or(0, |c| c.span().start);
                d = d.fix(
                    format!(
                        "the module `{module}` declares a {} `{}`: import it",
                        item.kind.noun(),
                        m.name
                    ),
                    Span::at(first),
                    format!("use {module}::{{{}}};\n", m.name),
                );
            } else if let Some((module, standing)) = self.by_rule_elsewhere(m.name) {
                let first = self
                    .f
                    .parsed
                    .tree
                    .root()
                    .children()
                    .next()
                    .map_or(0, |c| c.span().start);
                d = d.fix(
                    format!(
                        "the module `std::{module}` declares a {} `{}`: import it",
                        standing_noun(standing),
                        m.name
                    ),
                    Span::at(first),
                    format!("use std::{module}::{{{}}};\n", m.name),
                );
            } else if let Some(near) = m.near.clone().or_else(|| self.nearest_outer(m.name)) {
                d = d.fix(format!("a name in scope is `{near}`"), m.spans[0], near);
            } else if let Some(item) = hidden {
                d = d.note(format!(
                    "the module `{}` declares a {} `{}`, visible only in {}",
                    self.w.module(item.module).shown(),
                    item.kind.noun(),
                    m.name,
                    item.vis.reach()
                ));
            }
            self.diags.push(d);
        }
    }

    /// The module of `std` that declares a name with no source, if one
    /// does and the standard library is loaded.
    fn by_rule_elsewhere(&self, name: &str) -> Option<(&'static str, Standing)> {
        self.w.std?;
        BUILTIN
            .iter()
            .chain(PLANNED)
            .find(|(n, m, _)| *n == name && *m != "prim")
            .map(|(_, m, s)| (*m, *s))
    }

    /// `mod.vis.signature`: a declaration's signature mentions only what
    /// is visible wherever the declaration is.
    fn check_exposed(&mut self, at: Node<'w>, def: Def) {
        if !self.quiet
            && let Some(owner) = self.signature_owner.or(self.foreign_signature)
            && let Def::Item(target) | Def::Variant(target, _) = def
            && owner != Owner::Item(target)
        {
            let source = self.implementation_header
                || self.signature.as_ref().is_some_and(|(vis, _)| {
                    *vis == Vis::Public
                        && self.w.visibility_covers(self.w.item(target), *vis, self.id)
                });
            if source && let Some(signature) = self.signature_owner {
                self.signature_uses.push(SignatureUse {
                    owner: signature,
                    target,
                    span: at.span(),
                    source: true,
                    foreign: self.foreign_signature == Some(signature),
                });
            }
            if let Some(foreign) = self.foreign_signature
                && (!source || self.signature_owner != Some(foreign))
            {
                self.signature_uses.push(SignatureUse {
                    owner: foreign,
                    target,
                    span: at.span(),
                    source: false,
                    foreign: true,
                });
            }
        }
        let Some((vis, owner)) = &self.signature else {
            return;
        };
        let vis = *vis;
        if let Def::Local(local) = def {
            if let Some((_, fv)) = self
                .field_visibility
                .iter()
                .find(|(tok, _)| *tok == local.decl)
                && *fv < vis
            {
                self.error(Diagnostic::new(codes::SIGNATURE_EXPOSES,
                    format!("{owner} mentions the less visible field `{}`", self.text(at)), at.span(),
                    format!("visible only in {}", fv.reach()))
                    .also(self.f.parsed.tree.node(local.decl).span(), "the field declared here")
                    .help("give the referenced field at least the same visibility, or narrow this declaration"));
            }
            return;
        }
        let id = match def {
            Def::Item(id) | Def::Variant(id, _) => id,
            _ => return,
        };
        let item = self.w.item(id);
        if self.w.visibility_covers(item, vis, self.id) {
            return;
        }
        let d = Diagnostic::new(
            codes::SIGNATURE_EXPOSES,
            format!(
                "{owner} is visible in {}, and its declaration mentions `{}`, which is visible only in {}",
                self.w.visibility_reach(vis, self.id),
                item.name,
                self.w.visibility_reach(item.vis, item.file)
            ),
            at.span(),
            format!(
                "visible only in {}",
                self.w.visibility_reach(item.vis, item.file)
            ),
        );
        let label = match item.vis {
            Vis::File => "declared with no visibility".to_string(),
            v => format!("declared {}", self.w.visibility_written(v, item.file)),
        };
        let d = self.at_declaration(d, item, label).help(format!(
            "declare `{}` {}, or make {owner} less visible",
            item.name,
            self.w.visibility_written(vis, self.id)
        ));
        self.error(d);
    }

    /// A path, given the tokens of its names. The first is looked up; each
    /// later one is a member of the one before.
    fn parent_path_step(&mut self, module: ModuleId, at: Node<'w>) -> Def {
        self.w
            .parent_module(module)
            .map(Def::Module)
            .unwrap_or_else(|| {
                self.error(Diagnostic::new(
                    codes::UNRESOLVED,
                    "the crate root has no parent module",
                    at.span(),
                    "no `super` here",
                ));
                Def::Unresolved
            })
    }

    fn path(&mut self, names: &[Node<'w>], absolute: bool) -> Def {
        let Some(first) = names.first().copied() else {
            return Def::Unresolved;
        };
        let final_namespace = self.type_namespace;
        self.type_namespace = final_namespace || names.len() > 1;
        let mut parent_path = false;
        let anchor = if absolute {
            let alias = self.text(first);
            Some(
                self.w
                    .package_named_from(self.f.module, alias)
                    .map(|id| Def::Module(self.w.packages[id.0 as usize].root))
                    .unwrap_or_else(|| {
                        self.error(Diagnostic::new(
                            codes::UNRESOLVED,
                            format!("there is no direct dependency named `{alias}`"),
                            first.span(),
                            "a path starting with `::` needs a dependency alias",
                        ));
                        Def::Unresolved
                    }),
            )
        } else if names.len() > 1 && self.organized {
            let root = self.w.packages[self.w.module(self.f.module).package.0 as usize].root;
            match self.text(first) {
                "crate" => Some(Def::Module(root)),
                "self" => Some(Def::Module(self.f.module)),
                "super" => {
                    parent_path = true;
                    Some(self.parent_path_step(self.f.module, first))
                }
                text => {
                    if self.existing(text, true).is_some() {
                        None
                    } else {
                        self.w
                            .package_named_from(self.f.module, text)
                            .map(|id| Def::Module(self.w.packages[id.0 as usize].root))
                    }
                }
            }
        } else {
            None
        };
        let mut def = if let Some(anchor) = anchor {
            anchor
        } else if names.len() > 1
            && let Some(p) = self
                .existing(self.text(first), false)
                .filter(|d| self.proposition(*d))
        {
            if self.existing(self.text(first), true).is_some() {
                self.error(Diagnostic::new(codes::UNDECIDED_QUALIFIER,
                    "qualification shared by a proposition and a type is not supported yet", first.span(),
                    "this spelling selects two different namespaces")
                    .note("the owner decision in issues/proposition-namespace-qualification.md is still open")
                    .help("use distinct declaration names for the proposition and the type"));
                Def::Unresolved
            } else {
                p
            }
        } else {
            self.lookup(first)
        };
        self.type_namespace = final_namespace;
        self.used(first, def);
        self.check_exposed(first, def);
        for (i, name) in names[1..].iter().enumerate() {
            if parent_path && self.text(*name) == "super" {
                if let Def::Module(module) = def {
                    def = self.parent_path_step(module, *name);
                }
                self.used(*name, def);
                continue;
            }
            parent_path = false;
            if let Def::Module(m) = def {
                self.type_namespace = final_namespace || i + 2 < names.len();
                // `member_of_module` records the use
                def = self.member_of_module(m, *name);
                self.type_namespace = final_namespace;
                self.check_exposed(*name, def);
                continue;
            }
            def = match def {
                Def::Item(id) => {
                    let text = self.text(*name);
                    match self.w.item(id).variant(text, self.f.module) {
                        Some(i) => Def::Variant(id, i),
                        None => Def::Member,
                    }
                }
                Def::Unresolved => Def::Unresolved,
                _ => Def::Member,
            };
            self.used(*name, def);
        }
        if let Def::Module(m) = def {
            self.module_as_value(*names.last().expect("a path has a name"), m);
        }
        def
    }

    #[cold]
    fn module_as_value(&mut self, last: Node<'w>, m: ModuleId) {
        self.error(
            Diagnostic::new(
                codes::NOT_A_VALUE,
                format!("`{}` is a module", self.text(last)),
                last.span(),
                "a module, where a value or a type is needed",
            )
            .help(format!(
                "name something the module declares: `{}::Name`",
                self.text(last)
            ))
            .note(format!("it is the module `{}`", self.w.module(m).shown())),
        );
    }

    // A bare name has no qualifier to look up in a different namespace.
    // Keep that common case out of the multi-segment path walk.
    fn bare_name(&mut self, name: Node<'w>) -> Def {
        let def = self.lookup(name);
        self.used(name, def);
        self.check_exposed(name, def);
        if let Def::Module(m) = def {
            self.module_as_value(name, m);
        }
        def
    }

    // ---- binding -------------------------------------------------------

    /// End a scope: forget the locals bound since `scope`, but remember
    /// them as gone, for the message when one is used too late.
    fn leave(&mut self, scope: usize) {
        self.gone.extend(self.locals.drain(scope..));
    }

    fn bind(&mut self, name: Node<'w>, kind: LocalKind) {
        self.locals.push((
            self.text(name),
            Local {
                decl: name.index(),
                kind,
                type_namespace: self.type_namespace,
            },
        ));
    }

    /// Bind names that are declared together, none of which may repeat:
    /// the parameters of one function, the names of one pattern.
    fn bind_group(&mut self, from: usize, name: Node<'w>, kind: LocalKind) {
        let text = self.text(name);
        if let Some((_, earlier)) = self.locals[from..].iter().find(|(n, _)| *n == text) {
            let first = self.f.parsed.tree.node(earlier.decl).span();
            let what = kind.noun();
            self.error(
                Diagnostic::new(
                    codes::DECLARED_TWICE,
                    format!("`{text}` is declared twice"),
                    name.span(),
                    format!("a second {what} named `{text}`"),
                )
                .also(first, "the first"),
            );
        }
        self.bind(name, kind);
    }

    /// What a path refers to in one namespace, with nothing recorded or
    /// reported.
    fn probe(&mut self, names: &[Node<'w>], absolute: bool, ty: bool) -> Def {
        let save = (
            self.uses.len(),
            self.diags.len(),
            self.missing.len(),
            self.type_namespace,
        );
        let quiet = std::mem::replace(&mut self.quiet, true);
        self.type_namespace = ty;
        let def = self.path(names, absolute);
        self.uses.truncate(save.0);
        self.diags.truncate(save.1);
        self.missing.truncate(save.2);
        self.type_namespace = save.3;
        self.quiet = quiet;
        def
    }

    /// Takes back what resolving `names` since `save` recorded and
    /// reported, to resolve them again in the other namespace: a name
    /// not found was added to the names reported missing.
    fn take_back(&mut self, save: (usize, usize, usize), names: &[Node<'w>]) {
        self.uses.truncate(save.0);
        self.diags.truncate(save.1);
        if self.missing.len() > save.2 {
            self.missing.truncate(save.2);
        } else if let Some(&first) = names.first() {
            let text = self.text(first);
            if let Some(m) = self.missing.iter_mut().find(|m| m.name == text)
                && m.spans.last() == Some(&first.span())
            {
                m.spans.pop();
            }
        }
    }

    /// The type arguments in a pattern's path, each after its segment
    /// (`syntax.any.pattern`). They never introduce names: `Any<S>(p)` is
    /// rejected for `Any::<S>(p)`.
    fn pattern_arguments(&mut self, p: Node<'w>, def: Def) {
        let mut segment = None;
        for c in p.children() {
            if is_name(c.kind()) {
                segment = Some(c);
            } else if c.kind() == Kind::GenericArgs {
                let target = segment
                    .and_then(|n| {
                        self.uses
                            .iter()
                            .rev()
                            .find(|u| u.at == n.index())
                            .map(|u| u.def)
                    })
                    .unwrap_or(def);
                let closure_form = matches!(
                    c.children().filter(|a| !a.is_token()).collect::<Vec<_>>().as_slice(),
                    [a] if a.kind() == Kind::ClosureType
                );
                if is_any_builtin(target) && !closure_form {
                    let head = segment.map_or("Any", |n| self.text(n));
                    let args = self.text(c);
                    let inner = args
                        .strip_prefix('<')
                        .and_then(|a| a.strip_suffix('>'))
                        .unwrap_or(args);
                    self.error(
                        Diagnostic::new(
                            codes::HIDDEN_NAMES,
                            "names for hidden types are introduced with `::<..>`",
                            c.span(),
                            "type arguments, not new names",
                        )
                        .help(format!("write `{head}::<{inner}>(..)`")),
                    );
                    continue;
                }
                self.arguments(c, target);
            }
        }
    }

    /// The names in `Any::<S, _>(p)` or `Alias::<S>(p)`: new hidden types
    /// or logical values (`syntax.any.pattern`, `gen.any.destructure.fresh`).
    /// Types decide which each is, so each name is in both namespaces.
    fn hidden_names(&mut self, hidden: Node<'w>, def: Def, path: &[Node<'w>], group: usize) {
        if def != Def::Unresolved && !self.is_any(def) {
            let head = path.last().map_or("", |n| self.text(*n));
            self.error(
                Diagnostic::new(
                    codes::HIDDEN_NAMES,
                    "`::<..>` names the hidden types of a trait value",
                    hidden.span(),
                    format!("`{head}` is not a trait value type"),
                )
                .help("in a pattern, type arguments follow a name directly, without `::`"),
            );
            return;
        }
        let listed = self.locals.len();
        for name in hidden.children().filter(|c| c.kind() == Kind::Ident) {
            let text = self.text(name);
            // a name repeated in the list is declared twice, not a clash
            let repeated = self.locals[listed..].iter().any(|(n, _)| *n == text);
            let clash = if repeated {
                None
            } else {
                let ty = self.probe(&[name], false, true);
                let value = self.probe(&[name], false, false);
                let logical = matches!(value, Def::Local(l)
                    if matches!(l.kind, LocalKind::Generic | LocalKind::Binder | LocalKind::Hidden));
                if ty != Def::Unresolved {
                    Some(ty)
                } else {
                    logical.then_some(value)
                }
            };
            if let Some(earlier) = clash {
                let what = if self.in_namespace(earlier, true) {
                    "type"
                } else {
                    "logical value"
                };
                self.error(
                    Diagnostic::new(
                        codes::HIDDEN_NAMES,
                        format!("`{text}` is already a {what} here"),
                        name.span(),
                        "a hidden type must have a new name",
                    )
                    .help("choose a name not in scope, or write `_`"),
                );
            }
            self.bind_group(group, name, LocalKind::Hidden);
        }
    }

    /// The names a pattern binds, and the paths it uses.
    fn pattern(&mut self, p: Node<'w>, group: usize) {
        match p.kind() {
            // A splice operand and call arguments are value reads.
            // Neither the macro nor its arguments introduce names here.
            Kind::MacroPat => {
                for child in p.children().filter(|n| !n.is_token()) {
                    self.walk(child);
                }
            }
            Kind::IdentPat => {
                let Some(name) = p.child(Kind::Ident) else {
                    if let Some(operand) = p.child(Kind::Splice) {
                        self.walk(operand);
                    }
                    return;
                };
                if let Some(generic) = self.const_generic(name) {
                    // `N` would bind a new name, hiding the parameter
                    // (`ops.pat.const`)
                    self.used(name, Def::Local(generic));
                    self.error(
                        Diagnostic::new(
                            codes::NOT_A_VALUE,
                            "a const generic parameter is not a pattern",
                            name.span(),
                            "a const generic parameter",
                        )
                        .note("a pattern names a constant item or a literal; the value of a const generic parameter is known only at each use")
                        .help(format!("bind the value and compare it in a guard: `x if x == {}`", self.text(name))),
                    );
                    return;
                }
                match self.matched_name(name) {
                    Some(def) => self.used(name, def),
                    None => self.bind_group(group, name, LocalKind::Let),
                }
            }
            Kind::BindPat => {
                // `x @ p` (`ops.pat.bind`), or a proof pattern `Arm @ h`
                // when the name before `@` is a constructor
                let mut parts = p.children().filter(|c| is_pattern(c.kind()));
                let (Some(first), after) = (parts.next(), parts.next()) else {
                    return;
                };
                let name = first.child(Kind::Ident);
                match name.and_then(|n| self.matched_name(n).map(|d| (n, d))) {
                    Some((n, def)) => {
                        self.used(n, def);
                        let proof = after
                            .filter(|a| a.kind() == Kind::IdentPat)
                            .and_then(|a| a.child(Kind::Ident));
                        match proof {
                            Some(h) => self.bind_group(group, h, LocalKind::Held),
                            None => {
                                if let Some(a) = after {
                                    self.pattern(a, group);
                                }
                            }
                        }
                    }
                    None => {
                        if let Some(n) = name {
                            self.bind_group(group, n, LocalKind::Let);
                        }
                        let Some(a) = after else { return };
                        if a.kind() == Kind::IdentPat
                            && let Some(second) = a.child(Kind::Ident)
                            && self.matched_name(second).is_none()
                        {
                            let x = name.map_or("", |n| self.text(n));
                            self.error(
                                Diagnostic::new(
                                    codes::PATTERN_BINDINGS,
                                    format!(
                                        "`{x} @ {}` binds one value twice",
                                        self.text(second)
                                    ),
                                    p.span(),
                                    "two new names for one value",
                                )
                                .note("`x @ p` binds `x` to the value `p` matches; after `@` comes a pattern that tests the value")
                                .help(format!("write `{x}` alone")),
                            );
                            return;
                        }
                        self.pattern(a, group);
                    }
                }
            }
            Kind::OrPat => self.alternatives(p, group),
            Kind::RangePat => {
                // each end is a literal or a constant (`ops.pat.range`)
                for end in p.children().filter(|c| is_pattern(c.kind())) {
                    match end.kind() {
                        Kind::IdentPat => {
                            let Some(name) = end.child(Kind::Ident) else {
                                continue;
                            };
                            match self.matched_name(name) {
                                Some(def) => self.used(name, def),
                                None => {
                                    let def = self.lookup(name);
                                    self.used(name, def);
                                    if matches!(def, Def::Local(_)) {
                                        self.error(
                                            Diagnostic::new(
                                                codes::NOT_A_VALUE,
                                                format!(
                                                    "`{}` is not a constant, and the end of a range pattern is one",
                                                    self.text(name)
                                                ),
                                                name.span(),
                                                "a local",
                                            )
                                            .note("the ends of a range pattern are literals or constants, so what the arm matches is known when the program is compiled")
                                            .help("test the value with a guard: `x if x <= n => ..`"),
                                        );
                                    }
                                }
                            }
                        }
                        _ => self.pattern(end, group),
                    }
                }
            }
            Kind::SlicePat | Kind::ParenPat => {
                for c in p.children().filter(|c| is_pattern(c.kind())) {
                    self.pattern(c, group);
                }
            }
            Kind::PathPat | Kind::TupleStructPat | Kind::StructPat => {
                let names: Vec<Node<'w>> = p
                    .children()
                    .take_while(|c| !matches!(c.kind(), Kind::LParen | Kind::LBrace))
                    .filter(|c| is_name(c.kind()))
                    .collect();
                let hidden = p.child(Kind::AnyNames);
                let old = self.type_namespace;
                // an alias of a trait value type names no constructor, but
                // `Alias(p)` and `Alias::<S>(p)` take it apart
                // (`gen.any.destructure`): found as a type when no value has
                // the name, as is any type before `::<..>`, for its message
                self.type_namespace = p.kind() == Kind::StructPat;
                let save = (self.uses.len(), self.diags.len(), self.missing.len());
                let mut def = self.path(&names, absolute_path(p));
                if def == Def::Unresolved && p.kind() == Kind::TupleStructPat {
                    let ty = self.probe(&names, absolute_path(p), true);
                    if self.is_any(ty) || (hidden.is_some() && ty != Def::Unresolved) {
                        self.take_back(save, &names);
                        self.type_namespace = true;
                        def = self.path(&names, absolute_path(p));
                    }
                }
                self.type_namespace = false;
                self.pattern_arguments(p, def);
                self.type_namespace = old;
                if let Some(hidden) = hidden {
                    self.hidden_names(hidden, def, &names, group);
                }
                for c in p.children() {
                    if is_pattern(c.kind()) {
                        self.pattern(c, group);
                    } else if c.kind() == Kind::FieldPat {
                        // `x: pattern`, or `x` alone, which binds `x`
                        match c.children().find(|s| is_pattern(s.kind())) {
                            Some(sub) => self.pattern(sub, group),
                            None => {
                                if let Some(name) = c.child(Kind::Ident) {
                                    self.bind_group(group, name, LocalKind::Let);
                                }
                            }
                        }
                    }
                }
            }
            Kind::WitnessPat => {
                for c in p.children() {
                    if is_pattern(c.kind()) {
                        self.pattern(c, group);
                    } else if c.kind() == Kind::Ident {
                        self.bind_group(group, c, LocalKind::Held);
                    }
                }
            }
            Kind::RefPat | Kind::TuplePat => {
                for c in p.children().filter(|c| is_pattern(c.kind())) {
                    self.pattern(c, group);
                }
            }
            _ => {}
        }
    }

    /// What a single name in a pattern is matched against: a constant, a
    /// unit variant or a constructor with no payload (`ops.pat.const`);
    /// `None` when the name binds. A local of the name hides either
    /// (choice 1).
    /// The const generic parameter a pattern's name would hide, if the
    /// innermost value of that name is one.
    fn const_generic(&self, name: Node<'w>) -> Option<Local> {
        let text = self.text(name);
        self.locals
            .iter()
            .rev()
            .find(|(n, l)| *n == text && !l.type_namespace)
            .map(|(_, l)| *l)
            .filter(|l| l.kind == LocalKind::Generic)
    }

    /// What a pattern that is one name matches: a constant or a variant
    /// without payload. `None` if the name binds (`mod.names.pattern`).
    fn matched_name(&mut self, name: Node<'w>) -> Option<Def> {
        let text = self.text(name);
        let outer = self
            .existing(text, false)
            .filter(|def| !matches!(def, Def::Local(_)));
        let invalid = match outer {
            Some(Def::Item(id)) => self.w.item(id).kind == ItemKind::Static,
            Some(Def::Variant(id, i)) => !self.w.unit_variant(id, i),
            _ => false,
        };
        if invalid {
            self.error(
                Diagnostic::new(
                    codes::NOT_A_VALUE,
                    format!("`{text}` cannot be matched as a bare pattern"),
                    name.span(),
                    "a static or a constructor with a payload",
                )
                .help("use a constant pattern, or write the constructor's payload pattern"),
            );
        }
        let matched = invalid
            || match outer {
                Some(Def::Item(id)) => {
                    matches!(self.w.item(id).kind, ItemKind::Const | ItemKind::Static)
                }
                Some(Def::Variant(id, i)) => self.w.unit_variant(id, i),
                Some(Def::Planned(i)) => PLANNED[i as usize].2 == Standing::Value,
                // an ambiguous name, or one whose import failed
                Some(Def::Unresolved) => true,
                _ => false,
            };
        // the lookup of a use also counts the imports it goes through
        let types = std::mem::replace(&mut self.type_namespace, false);
        let def = matched.then(|| self.lookup(name));
        self.type_namespace = types;
        def
    }

    /// `if c { a } else { b }` and `while c { a }`. The `let` links of `c`
    /// bind in the links after them and in `a`, not in `b`
    /// (`ops.match.if-let`). `if h: c` binds the proof `h` in `a` and `b`,
    /// not in `c` (`ops.match.named`).
    /// The names `# (..)` or `# {..}` binds after a `let`, a `let` link or
    /// a `for` pattern (`fn.contract.explicit`).
    fn perm_binds(&mut self, c: Node<'w>, group: usize) {
        let named = c
            .child(Kind::NamedPerms)
            .into_iter()
            .flat_map(|list| {
                list.children()
                    .filter(|entry| entry.kind() == Kind::PermEntry)
            })
            .filter_map(|entry| entry.children().filter(|t| t.kind() == Kind::Ident).nth(1));
        for name in c
            .children()
            .filter(|t| t.kind() == Kind::Ident)
            .chain(named)
        {
            self.bind_group(group, name, LocalKind::Held);
        }
    }

    /// Begin the names of one condition, unless one is being read
    /// already; what `end_condition` takes back.
    fn begin_condition(&mut self) -> Option<Option<usize>> {
        let outer = self.condition_start;
        self.condition_start = Some(self.condition_names.len());
        Some(outer)
    }

    fn end_condition(&mut self, group: Option<Option<usize>>) {
        let Some(outer) = group else { return };
        if let Some(start) = self.condition_start {
            self.condition_names.truncate(start);
        }
        self.condition_start = outer;
    }

    /// A name one condition binds: once only (`logic.facts.flow.named`).
    fn condition_name(&mut self, h: Node<'w>) {
        let text = self.text(h);
        let start = self.condition_start.unwrap_or(self.condition_names.len());
        if let Some((_, first)) = self.condition_names[start..]
            .iter()
            .find(|(n, _)| *n == text)
        {
            self.error(
                Diagnostic::new(
                    codes::DECLARED_TWICE,
                    format!("`{text}` is named twice"),
                    h.span(),
                    "named again in the same condition",
                )
                .also(*first, "the first"),
            );
        }
        self.condition_names.push((text, h.span()));
    }

    /// The operator of a chain whose operands may be named: `&&`, `||`
    /// or `==>` (`logic.facts.flow`).
    fn chain_operator(&self, n: Node<'w>) -> Option<&'w str> {
        let toks: Vec<Node<'w>> = n.children().filter(|c| c.is_token()).collect();
        let (a, b) = (toks.first()?, toks.last()?);
        let text = &self.f.text[a.span().start as usize..b.span().end as usize];
        matches!(text, "&&" | "||" | "==>").then_some(text)
    }

    /// The operands of a chain of one operator, read without regard to
    /// associativity; a parenthesized operand is a chain of its own.
    fn chain_operands(&self, n: Node<'w>, op: &str, into: &mut Vec<Node<'w>>) {
        for c in n.children().filter(|c| !c.is_token()) {
            if c.kind() == Kind::BinExpr && self.chain_operator(c) == Some(op) {
                self.chain_operands(c, op, into);
            } else {
                into.push(c);
            }
        }
    }

    /// `(h: c) && d`: `h` is in scope in the later operands of its chain
    /// only (`logic.facts.flow.named`).
    fn chain(&mut self, n: Node<'w>) {
        let op = self.chain_operator(n).unwrap_or_default();
        let mut operands = Vec::new();
        self.chain_operands(n, op, &mut operands);
        let group = match self.condition_start {
            Some(_) => None,
            None => self.begin_condition(),
        };
        let mut named = Vec::new();
        let last = operands.len().saturating_sub(1);
        // the names of the operands not yet reached, the nearest last
        let outer = self.later_names.len();
        let later = operands
            .iter()
            .rev()
            .filter(|o| o.kind() == Kind::NamedCond)
            .filter_map(|o| o.child(Kind::Ident));
        let later: Vec<_> = later.map(|h| (self.text(h), h.span())).collect();
        self.later_names.extend(later);
        for (i, &o) in operands.iter().enumerate() {
            if o.kind() == Kind::NamedCond && o.child(Kind::Ident).is_some() {
                self.later_names.pop();
            }
            if o.kind() != Kind::NamedCond {
                self.walk(o);
                continue;
            }
            self.children(o);
            match o.child(Kind::Ident) {
                Some(h) if i < last => {
                    self.condition_name(h);
                    self.bind(h, LocalKind::Held);
                    named.push(h.index());
                }
                _ => self.misplaced_name(o, i < last),
            }
        }
        self.later_names.truncate(outer);
        self.end_condition(group);
        // the names end with the chain; a `let` link's names do not
        for h in named {
            if let Some(at) = self.locals.iter().rposition(|(_, l)| l.decl == h) {
                let gone = self.locals.remove(at);
                self.gone.push(gone);
            }
        }
    }

    fn misplaced_name(&mut self, n: Node<'w>, operand: bool) {
        let d = if operand {
            Diagnostic::new(
                codes::MISPLACED_CONDITION_NAME,
                "a name on a condition is a name, not `_`",
                n.span(),
                "`_` names nothing",
            )
            .note("leave the parentheses out to name nothing")
        } else {
            Diagnostic::new(
                codes::MISPLACED_CONDITION_NAME,
                "a name on a condition goes on an operand of `&&`, `||` or `==>` that has a later operand",
                n.span(),
                "named here",
            )
            .note("the name is a proof for the later operands; `if h: c` names a whole condition")
        };
        self.error(d);
    }

    fn conditional(&mut self, n: Node<'w>) {
        let Some((cond, then, els)) = n.conditional_parts() else {
            self.children(n);
            return;
        };
        // a loop's `gives` sees only what is in scope before the loop
        // (`ops.loop.gives`)
        if let Some(g) = n.child(Kind::Gives) {
            self.walk(g);
        }
        let name = n.child(Kind::Ident);
        let outer = self.branch_names.len();
        self.chain_names(n);
        let scope = self.locals.len();
        let group = self.begin_condition();
        if let Some(h) = name {
            self.condition_name(h);
        }
        self.walk(cond);
        self.end_condition(group);
        if let Some(h) = name {
            self.bind(h, LocalKind::Held);
        }
        self.walk(then);
        self.leave(scope);
        if let Some(e) = els {
            // `else` knows the negation of a test by its name; the `else`
            // of a condition with a `let` knows no name
            // (`ops.match.named.let`)
            if let Some(h) = name.filter(|_| !has_let_link(cond)) {
                self.bind(h, LocalKind::Held);
            }
            self.walk(e);
            self.leave(scope);
        }
        self.branch_names.truncate(outer);
    }

    /// The names the conditions of an `if` chain bind, read before any
    /// branch is resolved: its `let` links' bindings and `if h: c` names,
    /// down the `else if`s.
    fn chain_names(&mut self, n: Node<'w>) {
        let mut at = Some(n);
        while let Some(cur) = at {
            let Some((cond, _, els)) = cur.conditional_parts() else {
                break;
            };
            if let Some(h) = cur.child(Kind::Ident) {
                self.branch_names.push((self.text(h), h.span()));
            }
            self.link_names(cond);
            at = els.filter(|e| e.kind() == Kind::IfExpr);
        }
    }

    fn link_names(&mut self, c: Node<'w>) {
        match c.kind() {
            Kind::LetExpr => {
                for p in c.children().filter(|p| is_pattern(p.kind())) {
                    self.pattern_names(p);
                }
            }
            Kind::BinExpr | Kind::ParenExpr => {
                for sub in c.children().filter(|s| !s.is_token()) {
                    self.link_names(sub);
                }
            }
            _ => {}
        }
    }

    fn pattern_names(&mut self, p: Node<'w>) {
        // a constant's name is found wherever it is used, so it is never
        // looked up here
        if p.kind() == Kind::IdentPat
            && let Some(name) = p.child(Kind::Ident)
        {
            self.branch_names.push((self.text(name), name.span()));
        }
        for sub in p.children().filter(|s| is_pattern(s.kind())) {
            self.pattern_names(sub);
        }
    }

    /// `p | q | ..` (`ops.pat.or`): every alternative binds the names of
    /// the first, and its names are the first's locals.
    fn alternatives(&mut self, p: Node<'w>, group: usize) {
        let alts: Vec<Node<'w>> = p.children().filter(|c| is_pattern(c.kind())).collect();
        let Some((&first, rest)) = alts.split_first() else {
            return;
        };
        let start = self.locals.len();
        self.pattern(first, group);
        let names: Vec<(&'w str, Local)> = self.locals[start..].to_vec();
        // the first name some alternative leaves out or adds, and where
        let mut problem: Option<(&'w str, Span, String)> = None;
        for &alt in rest {
            let here = self.locals.len();
            self.pattern(alt, here);
            let bound: Vec<(&'w str, Local)> = self.locals.drain(here..).collect();
            for (name, _) in &names {
                if problem.is_none() && !bound.iter().any(|(n, _)| n == name) {
                    problem = Some((name, alt.span(), format!("no `{name}` here")));
                }
            }
            for (name, local) in &bound {
                let at = self.f.parsed.tree.node(local.decl);
                match names.iter().find(|(n, _)| n == name) {
                    Some((_, same)) => self.used(at, Def::Local(*same)),
                    None if problem.is_none() => {
                        problem =
                            Some((name, at.span(), "not bound by the first alternative".into()));
                    }
                    None => {}
                }
            }
        }
        if let Some((name, at, label)) = problem {
            self.error(
                Diagnostic::new(
                    codes::PATTERN_BINDINGS,
                    format!("`{name}` is not bound in every alternative"),
                    at,
                    label,
                )
                .note("every alternative of `p | q` binds the same names, so the arm sees them whichever matched")
                .also(first.span(), "the first alternative"),
            );
        }
    }

    fn generics(&mut self, g: Node<'w>) {
        let from = self.locals.len();
        // all the names first: a bound may mention a later parameter
        for p in g.children() {
            if matches!(p.kind(), Kind::GenericParam | Kind::ConstParam)
                && let Some(name) = p.child(Kind::Ident)
            {
                self.type_namespace = p.kind() != Kind::ConstParam;
                self.bind_group(from, name, LocalKind::Generic);
                self.type_namespace = false;
            }
        }
        for p in g.children() {
            if let Some(name) = p.child(Kind::Ident) {
                let ty = self.generic_type(p);
                if let Some((_, l)) = self.locals[from..]
                    .iter_mut()
                    .find(|(_, l)| l.decl == name.index())
                {
                    l.type_namespace = ty;
                }
            }
        }
        let params: Vec<Node<'w>> = g
            .children()
            .filter(|p| matches!(p.kind(), Kind::GenericParam | Kind::ConstParam))
            .collect();
        let decls: Vec<u32> = params
            .iter()
            .filter_map(|p| p.child(Kind::Ident).map(|n| n.index()))
            .collect();
        let mut defaulted: Option<Node<'w>> = None;
        for p in g.children() {
            let from = self.uses.len();
            self.children(p);
            let Some(i) = params.iter().position(|q| q.index() == p.index()) else {
                continue;
            };
            let name = p.child(Kind::Ident).map_or("", |n| self.text(n));
            match generic_default(p) {
                Some(default) => {
                    let (lo, hi) = (default.index(), default.end_index());
                    let later = self.uses[from..].iter().find_map(|u| match u.def {
                        Def::Local(l)
                            if l.kind == LocalKind::Generic
                                && (lo..=hi).contains(&u.at)
                                && decls[i..].contains(&l.decl) =>
                        {
                            Some((u.at, l.decl))
                        }
                        _ => None,
                    });
                    if let Some((at, decl)) = later {
                        let used = self.f.parsed.tree.node(decl).text(&self.f.text);
                        let what = if decl == decls[i] {
                            "its own parameter".to_string()
                        } else {
                            format!("`{used}`, a later parameter")
                        };
                        self.error(
                            Diagnostic::new(
                                codes::MISPLACED_DEFAULT,
                                format!("the default of `{name}` mentions {what}"),
                                self.f.parsed.tree.node(at).span(),
                                "not declared before this default",
                            )
                            .help("a default may mention only the parameters declared before it"),
                        );
                    }
                    defaulted = Some(p);
                }
                None => {
                    // No list of arguments writes the type of a closure.
                    let id = p.child(Kind::Ident);
                    let closure = id.is_some_and(|n| {
                        proverb_syntax::expansion::is_closure_generic(n.text(&self.f.text))
                    });
                    if let Some(first) = defaulted.filter(|_| !closure) {
                        let earlier = first.child(Kind::Ident).map_or("", |n| self.text(n));
                        self.error(
                            Diagnostic::new(
                                codes::MISPLACED_DEFAULT,
                                format!("`{name}` has no default, and comes after `{earlier}`, which has one"),
                                p.span(),
                                "a parameter without a default",
                            )
                            .help("put the parameters with defaults last, or give this one a default"),
                        );
                    }
                }
            }
        }
    }

    /// Report each default in a parameter list that takes none.
    fn no_defaults(&mut self, g: Node<'w>, why: &str) {
        for p in g.children() {
            if let Some(default) = generic_default(p) {
                let name = p.child(Kind::Ident).map_or("", |n| self.text(n));
                self.error(Diagnostic::new(
                    codes::MISPLACED_DEFAULT,
                    format!("`{name}` takes no default: {why}"),
                    default.span(),
                    "a default",
                ));
            }
        }
    }

    /// Parameters, each visible to the types of those after it.
    fn params(&mut self, ps: Node<'w>, kind: LocalKind) {
        let from = self.locals.len();
        for p in ps.children() {
            match p.kind() {
                Kind::SelfParam => {
                    self.children(p);
                    if let Some(name) = p.child(Kind::SelfLower) {
                        self.bind(name, LocalKind::SelfValue);
                    }
                }
                Kind::Param => {
                    self.children(p);
                    if let Some(name) = p.child(Kind::Ident) {
                        self.bind_group(from, name, kind);
                    }
                }
                Kind::ClosureParam => {
                    for c in p.children().filter(|c| !is_pattern(c.kind())) {
                        self.walk(c);
                    }
                    for c in p.children().filter(|c| is_pattern(c.kind())) {
                        self.pattern(c, from);
                    }
                }
                _ => self.walk(p),
            }
        }
    }

    // A copied signature binds results in the same order and scope
    // as a written declaration. In particular `needs` cannot see them.
    fn result_names(&mut self, c: Node<'w>, results: &mut Vec<Node<'w>>) {
        if let Some(named) = c.child(Kind::NamedRet) {
            let scope = self.locals.len();
            self.params(named, LocalKind::Result);
            results.extend(
                named
                    .children()
                    .filter(|p| p.kind() == Kind::Param)
                    .filter_map(|p| p.child(Kind::Ident)),
            );
            self.leave(scope);
        } else {
            self.children(c);
        }
    }

    fn gives(&mut self, c: Node<'w>, results: &[Node<'w>]) {
        // the results are named in what is given, and what is
        // given is named only there
        let scope = self.locals.len();
        for r in results {
            self.bind_group(scope, *r, LocalKind::Result);
        }
        let foreign = self.foreign_signature.take();
        self.contract(c);
        self.foreign_signature = foreign;
        self.leave(scope);
    }

    /// The items of a contract clause: a name before `:` is bound for what
    /// follows it.
    fn contract(&mut self, clause: Node<'w>) {
        for item in clause.children() {
            if item.kind() != Kind::ContractItem {
                continue;
            }
            // `name: type` has its name as a token; a bare type does not
            let named = item
                .children()
                .find(|c| c.kind() != Kind::Mut)
                .filter(|c| c.kind() == Kind::Ident)
                .filter(|_| item.child(Kind::Colon).is_some());
            self.children(item);
            if let Some(name) = named {
                self.bind(name, LocalKind::Held);
            }
        }
    }

    // ---- declarations --------------------------------------------------

    /// The language of an `import` is one that the compiler has a provider
    /// for (`mod.import.language`).
    fn provider(&mut self, language: Node<'w>) {
        let name = language.text(&self.f.text);
        if name != "c" {
            self.error(Diagnostic::new(
                codes::NO_PROVIDER,
                format!("no provider for `{name}`; this compiler has `c`"),
                language.span(),
                "a language this compiler cannot import from",
            ));
        }
    }

    fn header(&mut self, header: Node<'w>, site: DeclarationSite) {
        if header.kind() == Kind::ForeignBlock
            && let Some(language) = header.child(Kind::Ident)
        {
            self.provider(language);
        }
        let Some(list) = header.child(Kind::ItemList) else {
            return;
        };
        let outer = std::mem::replace(&mut self.in_header, true);
        for item in list.children() {
            if item.kind() == Kind::ForeignBlock {
                self.header(item, site);
            } else if site == DeclarationSite::Header {
                self.top(item, site);
            } else if ItemKind::of(item.kind()).is_some() || item.kind() == Kind::ImplItem {
                self.declaration(item, site);
            }
        }
        self.in_header = outer;
    }

    /// A declaration at the top of a file or of a C import.
    fn top(&mut self, n: Node<'w>, site: DeclarationSite) {
        if n.kind() == Kind::ForeignBlock {
            self.header(n, DeclarationSite::Header);
            return;
        }
        if n.kind() == Kind::MacroInvocation {
            self.children(n);
            return;
        }
        if n.kind() == Kind::DeriveItem {
            // The first path names a trait and the second a macro.
            // A registration introduces no spelling of its own.
            let old = self.type_namespace;
            let mut paths = n.children().filter(|c| c.kind() == Kind::PathType);
            let mut valid = n.child(Kind::Vis).is_none()
                && n.child(Kind::Bounds).is_none()
                && n.child(Kind::Attr).is_none();
            for expected in [ItemKind::Interface, ItemKind::Macro] {
                let Some(path) = paths.next() else {
                    valid = false;
                    break;
                };
                self.type_namespace = expected == ItemKind::Interface;
                let def = self.path_type(path);
                valid &= matches!(self.canonical(def), Def::Item(id) if self.w.item(id).kind == expected)
                    && path.child(Kind::ValueArgs).is_none()
                    && !path
                        .children()
                        .any(|seg| seg.child(Kind::GenericArgs).is_some());
            }
            self.type_namespace = old;
            if !valid {
                self.error(Diagnostic::new(
                    codes::UNRESOLVED,
                    "a derive registration needs a trait and a macro",
                    n.span(),
                    "expected `derive Trait using maker;`",
                ));
            }
            return;
        }
        if ItemKind::of(n.kind()).is_none() && n.kind() != Kind::ImplItem {
            return;
        }
        // where the syntax is wrong, a name may be the parser's guess
        let span = n.span();
        let reported = &self.f.parsed.diags;
        debug_assert!(!reported.is_empty() || !n.has_error());
        let broken = !reported.is_empty()
            && (n.has_error()
                || reported
                    .iter()
                    .any(|d| (span.start..=span.end).contains(&d.primary.span.start)));
        self.gone.clear();
        let quiet = self.quiet;
        self.quiet = quiet || broken;
        self.signature_owner = if self.record_signatures {
            name_of(n).and_then(|name| {
                self.w
                    .module(self.f.module)
                    .names
                    .get(self.text(name))
                    .into_iter()
                    .flatten()
                    .copied()
                    .find(|id| {
                        let item = self.w.item(*id);
                        item.file == self.id && item.node == n.index()
                    })
                    .map(Owner::Item)
            })
        } else {
            None
        };
        self.foreign_signature = self.signature_owner.filter(|_| {
            n.kind() == Kind::TypeItem
                || (exposure::is_foreign_signature(n.kind()) && n.child(Kind::Extern).is_some())
        });
        self.declaration(n, site);
        self.foreign_signature = None;
        self.quiet = quiet;
    }

    /// Resolve a declaration using the visibility and trust rules of its site.
    fn declaration(&mut self, n: Node<'w>, site: DeclarationSite) {
        let scope = self.locals.len();
        let outer = (
            self.signature.take(),
            self.in_container,
            self.trusted_body.take(),
            self.container,
        );
        let inherited = self.member_visibility.take();
        let vis = inherited.unwrap_or_else(|| self.w.visibility_of(self.id, n));
        if inherited.is_some()
            && let Some(written) = n.child(Kind::Vis)
        {
            self.error(
                Diagnostic::new(
                    codes::INTERFACE_MEMBER,
                    "a trait member inherits the trait's visibility",
                    written.span(),
                    "an independent visibility modifier",
                )
                .help("remove this modifier; change the trait's visibility if needed"),
            );
        }
        let name = name_of(n).map_or("", |i| self.text(i));
        self.signature = (!matches!(site, DeclarationSite::Block | DeclarationSite::BlockHeader)
            && vis > Vis::File)
            .then(|| (vis, format!("`{name}`")));
        match n.kind() {
            Kind::FnItem => {
                if self.in_block {
                    self.local_functions.push(n.index());
                }
                self.function(n, site);
            }
            Kind::MacroItem => self.function(n, site),
            Kind::StructItem => {
                self.claim(n, site);
                self.structure(n, vis);
            }
            Kind::TraitItem | Kind::ImplItem => self.container(n),
            Kind::PropItem => {
                for c in n.children() {
                    match c.kind() {
                        Kind::Generics => self.generics(c),
                        Kind::Params => self.params(c, LocalKind::Param),
                        Kind::PropCtor => {
                            let inner = self.locals.len();
                            for part in c.children() {
                                match part.kind() {
                                    Kind::Params => self.params(part, LocalKind::Param),
                                    _ => self.walk(part),
                                }
                            }
                            self.leave(inner);
                        }
                        _ => self.walk(c),
                    }
                }
            }
            Kind::ConstItem | Kind::StaticItem => {
                let around = self.constant;
                // A quoted module constant is not a block-local constant.
                // Its splices refer to bindings of the producer.
                if site == DeclarationSite::Block
                    && !n.parent().is_some_and(|p| p.kind() == Kind::TemplateExpr)
                {
                    self.local_constant(n);
                }
                for c in n.children() {
                    // the type is the signature; the value is not
                    if c.kind() == Kind::Eq {
                        self.signature = None;
                    }
                    self.walk(c);
                }
                self.constant = around;
            }
            _ => {
                for c in n.children() {
                    match c.kind() {
                        Kind::Generics => self.generics(c),
                        Kind::Params => self.params(c, LocalKind::Param),
                        Kind::Bounds if matches!(n.kind(), Kind::EnumItem | Kind::UnionItem) => {
                            self.derive_list(c)
                        }
                        _ => self.walk(c),
                    }
                }
            }
        }
        self.leave(scope);
        (
            self.signature,
            self.in_container,
            self.trusted_body,
            self.container,
        ) = outer;
        self.member_visibility = inherited;
    }

    /// Enter a constant or a static of a block, which has one value for the
    /// whole program (`const.local`).
    fn local_constant(&mut self, n: Node<'w>) {
        self.local_constants.push(n.index());
        let what = match n.kind() {
            Kind::StaticItem => "static",
            _ => "constant",
        };
        self.constant = Some((self.locals.len(), what));
        if let Some(mark) = n.child(Kind::Mut) {
            self.error(
                Diagnostic::new(
                    codes::LOCAL_CONSTANT,
                    "a function cannot declare a `static mut`",
                    mark.span(),
                    "a value that can change",
                )
                .help("declare it in the module, outside the function"),
            );
        }
    }

    fn function(&mut self, n: Node<'w>, site: DeclarationSite) {
        let mut body_owner = None;
        if let Some(note) = n.child(Kind::TrustedNote) {
            let in_std = self.w.in_std(self.f.module);
            let has_body = n.child(Kind::Block).is_some();
            let in_c_import =
                matches!(site, DeclarationSite::Header | DeclarationSite::BlockHeader);
            let err = if in_c_import && n.child(Kind::Logic).is_some() {
                Some("a trusted C import must declare a runtime function")
            } else if site == DeclarationSite::BlockHeader && !in_std && !has_body {
                Some("move this trusted C import to module scope so its binding can be checked")
            } else if !in_c_import
                && !in_std
                && !has_body
                // an open function of a spec, completed by its
                // implementation (`mod.spec.items`)
                && !self.w.spec_blocks.get(&self.id).is_some_and(|b| {
                    b.kind == crate::organization::BlockKind::Spec
                })
            {
                Some("a trusted declaration outside a C import is allowed only in `std`")
            } else if self.in_header && has_body {
                Some("a trusted declaration ends in `;` and cannot have a body")
            } else if !self.gives_reason(note) {
                Some("a trusted declaration needs a nonempty reason")
            } else {
                None
            };
            if let Some(err) = err {
                self.error(Diagnostic::new(
                    codes::TRUSTED_DECLARATION,
                    err,
                    note.span(),
                    "trusted declaration",
                ));
            } else if has_body && !self.quiet {
                body_owner = Some((n.index(), note.index()));
            } else if site == DeclarationSite::Header && self.organized {
                self.trusted_c_imports.push(n.index());
            }
        }
        let mut results: Vec<Node<'w>> = Vec::new();
        // `#[decreases(e)]`'s measure is over the parameters
        // (`logic.fn.total`): resolved once they are bound
        let measures: Vec<Node<'w>> = n
            .children()
            .filter_map(proverb_syntax::decreases_measure)
            .collect();
        for c in n.children() {
            match c.kind() {
                Kind::Generics => self.generics(c),
                Kind::Params => {
                    self.params(c, LocalKind::Param);
                    for &m in &measures {
                        self.walk(m);
                    }
                }
                Kind::Attr => {
                    // the fn `#[decidable(p)]` names (`logic.decide.fn.proof`)
                    let decidable = c.child(Kind::Decidable);
                    if let Some(p) = decidable.and_then(proverb_syntax::decidable_proof) {
                        self.walk(p);
                    }
                }
                Kind::Ret => self.result_names(c, &mut results),
                Kind::Needs => {
                    let foreign = self.foreign_signature.take();
                    self.contract(c);
                    self.foreign_signature = foreign;
                }
                Kind::Gives => self.gives(c, &results),
                Kind::Block => {
                    self.trusted_body = body_owner;
                    self.signature = None;
                    self.foreign_signature = None;
                    if to_come(c) && !self.w.in_std(self.f.module) {
                        self.error(
                            Diagnostic::new(
                                codes::BODY_TO_COME,
                                "a body to come is written only in `std`",
                                c.span(),
                                "a body written `{ .. }`",
                            )
                            .note("only the standard library declares a function whose body is still to be written")
                            .help("write the function's body"),
                        );
                    }
                    self.walk(c);
                }
                _ => self.walk(c),
            }
        }
    }

    /// The constructor of a closed record determines its attribute type
    /// even through an import or a type alias. Two instantiations of a
    /// generic declaration need type arguments to decide equality.
    fn field_attributes(&mut self, field: Node<'w>, called: &str) {
        let mut attached = Vec::new();
        for attr in field.children().filter(|n| n.kind() == Kind::Attr) {
            for value in attr.children().filter(|n| !n.is_token()) {
                let path = match value.kind() {
                    Kind::StructExpr => value.child(Kind::PathExpr),
                    Kind::PathExpr => Some(value),
                    _ => None,
                };
                let Some(path) = path else {
                    self.walk(value);
                    continue;
                };
                // A bare name may be a constant or a unit record.
                let ty = value.kind() == Kind::StructExpr
                    || self.probe(&self.segments(path), absolute_path(path), false)
                        == Def::Unresolved;
                let old = std::mem::replace(&mut self.type_namespace, ty);
                let def = self.path_type(path);
                self.type_namespace = old;
                if value.kind() == Kind::StructExpr {
                    for part in value
                        .children()
                        .filter(|n| !n.is_token() && n.index() != path.index())
                    {
                        self.walk(part);
                    }
                }
                let Def::Item(id) = self.canonical(def) else {
                    continue;
                };
                let item = self.w.item(id);
                if item.kind != ItemKind::Struct
                    || self
                        .w
                        .file(item.file)
                        .parsed
                        .tree
                        .node(item.node)
                        .child(Kind::Generics)
                        .is_some()
                {
                    continue;
                }
                if let Some(&(_, first)) = attached.iter().find(|(key, _)| *key == id) {
                    self.error(
                        Diagnostic::new(
                            codes::DECLARED_TWICE,
                            format!("{called} already has a {}", item.name),
                            path.span(),
                            "second attribute of this type",
                        )
                        .also(first, "first attached here"),
                    );
                } else {
                    attached.push((id, path.span()));
                }
            }
        }
    }

    /// Whether the string after `trusted` says something.
    fn gives_reason(&self, note: Node<'w>) -> bool {
        note.child(Kind::Str)
            .and_then(|reason| proverb_syntax::lex::string_value(self.text(reason)))
            .is_some_and(|reason| !reason.trim().is_empty())
    }

    /// `trusted ".." struct x`: any thread may use the objects that foreign
    /// code makes of the type (`foreign.thread.object`).
    fn claim(&mut self, n: Node<'w>, site: DeclarationSite) {
        let Some(note) = n.child(Kind::TrustedNote) else {
            return;
        };
        let message = if !matches!(site, DeclarationSite::Header | DeclarationSite::BlockHeader) {
            "`trusted` stands only before a struct that an `import` declares"
        } else if !self.gives_reason(note) {
            "a trusted declaration needs a nonempty reason"
        } else {
            return;
        };
        self.error(Diagnostic::new(
            codes::TRUSTED_DECLARATION,
            message,
            note.span(),
            "trusted declaration",
        ));
    }

    fn structure(&mut self, n: Node<'w>, vis: Vis) {
        let name = n.child(Kind::Ident).map_or("", |i| self.text(i));
        let checked = self.signature.is_some();
        if let Some(generics) = n.child(Kind::Generics) {
            self.generics(generics);
        }
        // `#[repr(align(e))]` is over the struct's const parameters
        // (`layout.repr.align`)
        if let Some(align) = proverb_syntax::declared_align(n) {
            self.walk(align);
        }
        for c in n.children() {
            match c.kind() {
                Kind::Generics => {}
                Kind::Bounds => self.derive_list(c),
                Kind::Params => self.params(c, LocalKind::Param),
                Kind::FieldList => {
                    let from = self.locals.len();
                    for field in c.children().filter(|f| !f.is_token()) {
                        if field.kind() == Kind::Splice {
                            self.walk(field);
                            continue;
                        }
                        if field.kind() != Kind::Field {
                            continue;
                        }
                        let field_vis = self.w.visibility_of(self.id, field);
                        if !self.organized
                            && field_vis > vis
                            && let Some(written) = field.child(Kind::Vis)
                        {
                            // `mod.vis.fields`
                            let d = Diagnostic::new(
                                codes::FIELD_WIDER,
                                format!(
                                    "a field of `{name}` is visible in {}, and `{name}` only in {}",
                                    field_vis.reach(),
                                    vis.reach()
                                ),
                                written.span(),
                                "wider than the struct",
                            )
                            .note("a field is no more visible than its struct");
                            let d = match n.child(Kind::Vis) {
                                Some(v) => d.also(v.span(), "the struct's visibility"),
                                None => d.also(
                                    n.child(Kind::Ident).map_or(n.span(), |i| i.span()),
                                    "declared with no visibility, so for its file alone",
                                ),
                            };
                            self.error(d);
                        }
                        // a field's type is exposed as far as the field is
                        let field_name = field.child(Kind::Ident);
                        let called = field_name.map_or("", |f| self.text(f));
                        if field.child(Kind::Attr).is_some() {
                            self.signature = None;
                            self.field_attributes(field, called);
                        }
                        self.signature = (checked && field_vis.min(vis) > Vis::File).then(|| {
                            (
                                field_vis.min(vis),
                                format!("the field `{called}` of `{name}`"),
                            )
                        });
                        // The proof and its test see the same preceding fields.
                        for test in field
                            .children()
                            .filter(|a| a.kind() == Kind::Attr)
                            .filter_map(|a| a.child(Kind::FieldCheck))
                        {
                            self.children(test);
                        }
                        self.children(field);
                        if let Some(field_name) = field_name {
                            self.bind_group(from, field_name, LocalKind::Field);
                            self.field_visibility
                                .push((field_name.index(), field_vis.min(vis)));
                        }
                    }
                }
                _ => self.walk(c),
            }
        }
    }

    /// A path type, and what its last name refers to.
    /// `const` on a pointer type is C's `const` on what it points to,
    /// and is written only in a C import block (`trust.import.types`).
    fn const_mark(&mut self, mark: Node<'w>, def: Def) {
        if !self.in_header {
            self.error(Diagnostic::new(
                codes::CONST_MARK,
                "`const` marks a pointer type only in a C import block",
                mark.span(),
                "outside an `import c` block",
            ));
        } else if !matches!(def, Def::Builtin(i) if crate::names::BUILTIN[i as usize].0 == "Ptr") {
            self.error(Diagnostic::new(
                codes::CONST_MARK,
                "`const` marks only a pointer type, `Ptr<T>`",
                mark.span(),
                "the type after it is not `Ptr`",
            ));
        }
    }

    // Bare Any hides the single index of an expression or variable handle.
    // In nested runtime types the ordinary trait-value grammar still applies.
    fn erased_code_index(&mut self, n: Node<'w>) -> bool {
        let Some(args) = n.parent().filter(|a| a.kind() == Kind::GenericArgs) else {
            return false;
        };
        if args.children().filter(|x| !x.is_token()).count() != 1 {
            return false;
        }
        let Some(mut path) = args.parent() else {
            return false;
        };
        if path.kind() == Kind::PathSeg {
            let Some(parent) = path.parent() else {
                return false;
            };
            path = parent;
        }
        if path.kind() != Kind::PathType {
            return false;
        }
        matches!(self.probe(&self.segments(path), absolute_path(path), true), Def::Item(id)
            if self.w.is_lang(id,"macros.expr") || self.w.is_lang(id,"macros.var"))
    }

    fn path_type(&mut self, n: Node<'w>) -> Def {
        let def = self.resolve_segments(n);
        // A bare constructor in an expression infers the type from its
        // target. In a type the binder list is mandatory (syntax.any.type).
        if self.type_namespace
            && n.kind() == Kind::PathType
            && let Def::Builtin(i) = def
        {
            let (head, module, _) = BUILTIN[i as usize];
            if matches!((head, module), names::ANY | names::SOME)
                && let Some(seg) = n.children().filter(|c| c.kind() == Kind::PathSeg).last()
                && seg.child(Kind::GenericArgs).is_none()
                && n.child(Kind::GenericArgs).is_none()
                && !((head, module) == names::ANY && self.erased_code_index(n))
            {
                self.invalid_trait_value_argument(self.text(seg), seg.span(), "no type argument");
            }
        }
        def
    }

    fn resolve_segments(&mut self, n: Node<'w>) -> Def {
        // Most paths are one name with nothing else to resolve in it.
        if let Some(segment) = n.only_child()
            && segment.kind() == Kind::PathSeg
            && let Some(name) = segment.only_child()
            && is_name(name.kind())
        {
            // A closed template can refer to a helper, constructor or
            // copied bound that has a different meaning in this file.
            if matches!(n.kind(), Kind::PathExpr | Kind::PathType)
                && n.span().start >= self.template_from
                && let Some(def) = self
                    .template_scope
                    .and_then(|s| s.definition(n.span().start - self.template_from))
            {
                self.used(name, def);
                return def;
            }
            // A primitive in a closed generated signature has already
            // been resolved in its defining scope. Retain that identity
            // in the ordinary use table. Value paths still bind locally.
            if name.span().start >= self.template_from
                && n.kind() == Kind::PathType
                && self
                    .template_scope
                    .is_some_and(|s| s.template(name.span().start - self.template_from))
                && let Some(i) = names::find_in(BUILTIN, "prim", self.text(name))
            {
                let def = Def::Builtin(i as u16);
                self.used(name, def);
                return def;
            }
            return self.bare_name(name);
        }
        let mut segments = n
            .children()
            .filter(|c| c.kind() == Kind::PathSeg)
            .filter_map(|seg| seg.children().find(|c| is_name(c.kind())));
        let first = segments.next();
        let def = if let Some(second) = segments.next() {
            let first = first.expect("a second segment has a first");
            let absolute = absolute_path(n);
            match segments.next() {
                None => self.path(&[first, second], absolute),
                Some(third) => {
                    let mut names = vec![first, second, third];
                    names.extend(segments);
                    self.path(&names, absolute)
                }
            }
        } else {
            // Bind a generated constructor or forwarded callee by item.
            // Its type arguments still resolve in the new signature's
            // scope, including through a renamed import.
            if n.span().start >= self.template_from
                && matches!(n.kind(), Kind::PathType | Kind::PathExpr)
                && let Some(def) = self
                    .template_scope
                    .and_then(|s| s.definition(n.span().start - self.template_from))
                && let Some(name) = first
            {
                self.used(name, def);
                def
            } else {
                self.path(first.as_slice(), absolute_path(n))
            }
        };
        // type arguments and logical indices are ordinary uses
        let old = self.type_namespace;
        self.type_namespace = false;
        for c in n.children() {
            match c.kind() {
                Kind::PathSeg => {
                    for part in c.children() {
                        if part.kind() == Kind::GenericArgs {
                            // Only generic arguments need their segment's
                            // declaration. Ordinary names already resolved above.
                            let target = c
                                .children()
                                .find(|n| is_name(n.kind()))
                                .and_then(|n| {
                                    self.uses
                                        .iter()
                                        .rev()
                                        .find(|u| u.at == n.index())
                                        .map(|u| u.def)
                                })
                                .unwrap_or(def);
                            match self.own_member_namespaces(n, c, target) {
                                Some(spaces) => self.arguments_in(part, &spaces),
                                None => self.arguments(part, target),
                            }
                        } else if !part.is_token() {
                            self.walk(part);
                        }
                    }
                }
                Kind::GenericArgs => self.arguments(c, def),
                _ => self.walk(c),
            }
        }
        self.type_namespace = old;
        def
    }

    /// The module that declares what a name of a type or a trait
    /// refers to. A name declared by rule or not yet declared is declared
    /// by its module of `std` (`mod.std.builtin`); `Some(None)` if the
    /// standard library has no such module. `None` when there is nothing
    /// to check (a generic parameter, `Self`, a name not found).
    fn declared_in(&self, def: Def) -> Option<Option<ModuleId>> {
        match self.canonical(def) {
            Def::Item(id) => Some(Some(self.w.item(id).module)),
            Def::Builtin(i) => Some(self.w.std_module(BUILTIN[i as usize].1)),
            Def::Planned(i) => Some(self.w.std_module(PLANNED[i as usize].1)),
            _ => None,
        }
    }

    /// `gen.impl.coherence`, `mod.coherence`: an implementation of an
    /// trait is written in the module of the trait or of the type.
    fn coherence(&mut self, iface: Node<'w>, iface_def: Def, ty: Node<'w>, ty_def: Def) {
        // A structural model belongs to the module of the modeled type.
        // The type checker rejects projections with replacement models.
        let (ty, ty_def) = if matches!(self.canonical(ty_def), Def::Planned(i) if PLANNED[i as usize].0 == "ModelOf")
            && let Some(inner) = ty
                .children()
                .filter_map(|s| s.child(Kind::GenericArgs))
                .last()
                .and_then(|a| a.child(Kind::PathType))
            && let Some(token) = self.segments(inner).last()
            && let Some(usage) = self.uses.iter().rev().find(|u| u.at == token.index())
        {
            (inner, usage.def)
        } else {
            (ty, ty_def)
        };
        let (Some(of_iface), Some(of_ty)) = (self.declared_in(iface_def), self.declared_in(ty_def))
        else {
            return;
        };
        let here = Some(self.f.module);
        if of_iface == here || of_ty == here {
            return;
        }
        let last = |r: &Self, x: Node<'w>| {
            r.segments(x)
                .last()
                .map_or_else(String::new, |s| r.text(*s).to_string())
        };
        let (iface_name, ty_name) = (last(self, iface), last(self, ty));
        let module_of = |r: &Self, m: Option<ModuleId>| match m {
            Some(m) => format!("`{}`", r.w.module(m).shown()),
            None => "the standard library".to_string(),
        };
        let mut d = Diagnostic::new(
            codes::INCOHERENT_IMPL,
            format!(
                "`{iface_name}` is implemented for `{ty_name}` in a module that declares neither"
            ),
            Span::new(iface.span().start, ty.span().end),
            "written here",
        );
        for (def, what) in [(iface_def, "the trait"), (ty_def, "the type")] {
            if let Def::Item(id) = def {
                let item = self.w.item(id);
                d = self.at_declaration(d, item, format!("{what}, declared here"));
            }
        }
        let this = self.w.module(self.f.module).shown();
        d = d
            .note(if of_iface == of_ty {
                format!(
                    "both are declared in {}, and this module is `{this}`",
                    module_of(self, of_iface)
                )
            } else {
                format!(
                    "the trait is declared in {}, the type in {}, and this module is `{this}`",
                    module_of(self, of_iface),
                    module_of(self, of_ty)
                )
            })
            .note("an implementation is written beside its trait or beside its type, so that there is at most one and it can be found");
        // a program does not write in the standard library
        let mut modules: Vec<String> = [of_iface, of_ty]
            .into_iter()
            .flatten()
            .filter(|m| !self.w.in_std(*m) || self.w.in_std(self.f.module))
            .map(|m| format!("`{}`", self.w.module(m).shown()))
            .collect();
        modules.dedup();
        d = if modules.is_empty() {
            d.help(format!(
                "wrap `{ty_name}` in a struct of this module and implement `{iface_name}` for that"
            ))
        } else {
            d.help(format!(
                "move the implementation to {}, or wrap `{ty_name}` in a struct of this module",
                modules.join(" or ")
            ))
        };
        self.error(d);
    }

    /// `mod.std.builtin`: an `impl` block with no trait for a primitive
    /// type is written only in `std::prim`, the module that declares it.
    fn inherent(&mut self, ty: Node<'w>, def: Def) {
        let def = self.canonical(def);
        if let Def::Item(id) = def {
            let item = self.w.item(id);
            if self.w.module(item.module).package != self.w.module(self.f.module).package {
                let d = Diagnostic::new(
                    codes::INCOHERENT_IMPL,
                    format!(
                        "only the package declaring `{}` gives it methods of its own",
                        self.text(ty)
                    ),
                    ty.span(),
                    "an ordinary implementation outside the defining package",
                );
                self.error(self.at_declaration(d, item, "the type is declared here".into())
                    .help("move the implementation into the defining package, or implement a trait declared here"));
            }
            return;
        }
        let Def::Builtin(i) = def else {
            return;
        };
        if BUILTIN[i as usize].1 != "prim" || self.w.std_module("prim") == Some(self.f.module) {
            return;
        }
        let name = self.text(ty);
        let d = Diagnostic::new(
            codes::INCOHERENT_IMPL,
            format!("only `std::prim` gives `{name}` methods of its own"),
            ty.span(),
            "an `impl` block with no trait",
        )
        .note(format!(
            "`{name}` is declared by the standard library, in `std::prim`; its own methods are callable everywhere, so only that module adds them"
        ))
        .help(format!(
            "declare a trait and implement it for `{name}` beside the trait, or wrap `{name}` in a struct of this module"
        ));
        self.error(d);
    }

    fn record_trait_impl(&mut self, header: &[(Node<'w>, Def)], owner: Owner, uses_from: usize) {
        let [(interface, Def::Item(trait_id)), (self_type, receiver)] = header else {
            return;
        };
        let tr = self.w.item(*trait_id);
        if tr.kind != ItemKind::Interface || tr.vis != Vis::Public {
            return;
        }
        let krate = self.w.module(self.f.module).package;
        let receiver = self.canonical(*receiver);
        let mut inputs = vec![Def::Item(*trait_id), receiver];
        // Selection requires the client to have the trait and all the nominal
        // identities in its application, including inside a structural receiver.
        // Bounds and value terms do not make an implementation publicly selectable.
        for reference in &self.signature_uses[uses_from..] {
            let within = |node: Node<'_>| {
                let span = node.span();
                span.start <= reference.span.start && reference.span.end <= span.end
            };
            if reference.owner == owner
                && (within(*interface) || within(*self_type))
                && matches!(
                    self.w.item(reference.target).kind,
                    ItemKind::Struct
                        | ItemKind::Enum
                        | ItemKind::Union
                        | ItemKind::Perm
                        | ItemKind::Type
                )
            {
                inputs.push(self.canonical(Def::Item(reference.target)));
            }
        }
        let mut local_inputs = Vec::new();
        for input in inputs {
            if let Def::Item(id) = input {
                let item = self.w.item(id);
                if item.vis != Vis::Public {
                    return;
                }
                if self.w.module(item.module).package == krate && !local_inputs.contains(&id) {
                    local_inputs.push(id);
                }
            }
        }
        if !local_inputs.is_empty() {
            self.public_impls.push(Implementation {
                owner,
                local_inputs,
                receiver: match receiver {
                    Def::Item(id) => Some(id),
                    _ => None,
                },
                trait_impl: true,
            });
        }
    }

    /// A trait or an `impl` block.
    fn container(&mut self, n: Node<'w>) {
        self.in_container = true;
        self.container = Some(n);
        let enclosing_signature_owner = self.signature_owner;
        let inherited = (n.kind() == Kind::TraitItem).then(|| self.w.visibility_of(self.id, n));
        let implements = n.kind() == Kind::ImplItem && n.child(Kind::For).is_some();
        let record_impl = n.kind() == Kind::ImplItem
            && self.record_signatures
            && !self.in_block
            && !self.quiet
            && self
                .w
                .edges(self.w.module(self.f.module).package)
                .is_some_and(|e| e.library)
            && (implements
                || n.child(Kind::ItemList).is_some_and(|list| {
                    list.children()
                        .any(|item| self.w.visibility_of(self.id, item) == Vis::Public)
                }));
        let impl_owner = Owner::Impl(self.id, n.index());
        let uses_from = self.signature_uses.len();
        if n.kind() == Kind::ImplItem {
            self.signature = None;
        }
        if record_impl {
            self.signature_owner = Some(impl_owner);
            self.implementation_header = true;
        }
        // `impl Trait for Type`: the two, in order
        let mut types: Vec<(Node<'w>, Def)> = Vec::new();
        for c in n.children() {
            match c.kind() {
                Kind::Ident if implements && !self.in_block && self.text(c) == "derive" => {
                    self.derive_impls.push(n.index());
                }
                Kind::PathType if implements => {
                    self.type_namespace = true;
                    let def = self.path_type(c);
                    self.type_namespace = false;
                    types.push((c, def));
                    if let [(iface, i), (ty, t)] = types[..]
                        && !self.organized
                    {
                        self.coherence(iface, i, ty, t);
                    }
                }
                Kind::PathType if n.kind() == Kind::ImplItem && types.is_empty() => {
                    self.type_namespace = true;
                    let def = self.path_type(c);
                    self.type_namespace = false;
                    types.push((c, def));
                    self.inherent(c, def);
                }
                kind if implements && kind.is_type_node() => {
                    self.walk(c);
                    types.push((c, Def::Unresolved));
                }
                Kind::Generics => {
                    if n.kind() == Kind::ImplItem {
                        self.no_defaults(c, "the parameters of an `impl` header take none");
                    }
                    self.generics(c)
                }
                Kind::ItemList => {
                    self.implementation_header = false;
                    if record_impl {
                        if implements {
                            self.record_trait_impl(&types, impl_owner, uses_from);
                        } else if let Some((_, def)) = types.first()
                            && let Def::Item(id) = self.canonical(*def)
                            && self.w.item(id).vis == Vis::Public
                        {
                            self.public_impls.push(Implementation {
                                owner: impl_owner,
                                local_inputs: vec![id],
                                receiver: Some(id),
                                trait_impl: false,
                            });
                        }
                    }
                    let iface = if implements {
                        types.first().and_then(|(_, d)| match d {
                            Def::Item(id) => Some(*id),
                            _ => None,
                        })
                    } else {
                        None
                    };
                    // No source names the record of a closure, so nothing
                    // outside its file reaches what it implements.
                    let closure = match types.get(1) {
                        Some((_, Def::Item(id))) if implements => {
                            Invented::spelled(&self.w.item(*id).name)
                        }
                        _ => false,
                    };
                    let implemented = iface.filter(|_| !closure);
                    self.member_visibility =
                        inherited.or_else(|| implemented.map(|id| self.w.item(id).vis));
                    let declared: Vec<_> = iface
                        .into_iter()
                        .flat_map(|id| {
                            let i = self.w.item(id);
                            self.w
                                .file(i.file)
                                .parsed
                                .tree
                                .node(i.node)
                                .child(Kind::ItemList)
                                .into_iter()
                                .flat_map(|l| l.children())
                                .filter_map(name_of)
                                .map(|t| t.text(&self.w.file(i.file).text))
                                .collect::<Vec<_>>()
                        })
                        .collect();
                    for member in c.children() {
                        if iface.is_some()
                            && let Some(name) = name_of(member)
                            && !declared.contains(&self.text(name))
                        {
                            self.error(Diagnostic::new(codes::INTERFACE_MEMBER,
                                format!("the trait declares no member `{}`", self.text(name)), name.span(), "an extra implementation member")
                                .help("put the helper in an ordinary implementation or outside this trait implementation"));
                        }
                    }
                    for member in c.children() {
                        if matches!(member.kind(), Kind::TypeItem | Kind::ConstItem)
                            && let Some(name) = member.child(Kind::Ident)
                        {
                            self.type_namespace = member.kind() == Kind::TypeItem;
                            self.bind(name, LocalKind::Associated);
                            self.type_namespace = false;
                        }
                    }
                    let selected = self.selected_member.take();
                    for member in c.children().filter(|m| {
                        (ItemKind::of(m.kind()).is_some() || m.kind() == Kind::Splice)
                            && selected.is_none_or(|at| at == m.index())
                    }) {
                        if member.kind() == Kind::Splice {
                            // Resolve the repetition head in the macro's
                            // scope. Only its body sees the loop binding.
                            self.walk(member);
                            continue;
                        }
                        if let Some(g) = member.child(Kind::Generics) {
                            if member.kind() == Kind::TypeItem {
                                self.no_defaults(
                                    g,
                                    "the parameters of an associated type take none",
                                );
                            } else if implements {
                                self.no_defaults(
                                    g,
                                    "a member of a trait implementation takes the defaults its trait declares",
                                );
                            }
                        }
                        if n.kind() == Kind::ImplItem
                            && self.record_signatures
                            && !self.quiet
                            && !self.in_block
                            && member.kind() == Kind::FnItem
                            && member.child(Kind::Extern).is_some()
                            && self
                                .member_visibility
                                .unwrap_or_else(|| self.w.visibility_of(self.id, member))
                                == Vis::Public
                        {
                            let method = Owner::ForeignMethod(self.id, member.index());
                            self.foreign_methods.push(member.index());
                            self.foreign_signature = Some(method);
                            if member
                                .child(Kind::Params)
                                .is_some_and(|params| params.child(Kind::SelfParam).is_some())
                                && let Some((receiver, Def::Item(target))) = types.last()
                            {
                                self.signature_uses.push(SignatureUse {
                                    owner: method,
                                    target: *target,
                                    span: receiver.span(),
                                    source: false,
                                    foreign: true,
                                });
                            }
                        }
                        self.declaration(member, DeclarationSite::ModuleOrMember);
                        self.foreign_signature = None;
                    }
                    self.member_visibility = None;
                }
                _ => self.walk(c),
            }
        }
        self.implementation_header = false;
        self.signature_owner = enclosing_signature_owner;
    }

    // ---- everything else -----------------------------------------------

    fn children(&mut self, n: Node<'w>) {
        for c in n.children() {
            // half of a tree is tokens, which hold nothing to resolve
            if !c.is_token() {
                self.walk(c);
            } else if c.kind() == Kind::LeftOut {
                self.left_out(c);
            }
        }
    }

    /// The names in a branch that configuration leaves out are not looked
    /// up, but an import that has one of them counts as used (`cfg.helpers`).
    fn left_out(&mut self, n: Node<'w>) {
        let mut used = Vec::new();
        for word in n.left_out_words(&self.f.text) {
            for ty in [false, true] {
                for block in &self.blocks {
                    block.lookup(word, ty);
                }
                let imports = &self.w.imports;
                imports.lookup(self.w, self.f.module, word, ty, self.id, &mut used);
            }
        }
        let used = used.into_iter().map(|origin| (n.index(), origin));
        self.used_imports.extend(used);
    }

    /// A called path: a value, or an alias of a trait value type, which
    /// is that type's constructor (`gen.any.construct`) though no value
    /// has its name; found as a type when no value has the name.
    fn callee(&mut self, c: Node<'w>) {
        let old = self.type_namespace;
        self.type_namespace = false;
        let save = (self.uses.len(), self.diags.len(), self.missing.len());
        let def = self.path_type(c);
        if def == Def::Unresolved {
            let names = self.segments(c);
            let ty = self.probe(&names, absolute_path(c), true);
            if self.is_any(ty) {
                self.take_back(save, &names);
                self.type_namespace = true;
                self.path_type(c);
            }
        }
        self.type_namespace = old;
    }

    /// In a derive list the class or trait wins. Only look for a macro
    /// in the value namespace if the usual type lookup failed. Avoid
    /// allocating paths or looking up successful ordinary derives twice.
    fn derive_list(&mut self, n: Node<'w>) {
        for bound in n.children().filter(|b| b.kind() == Kind::Bound) {
            for x in bound.children() {
                if x.kind() != Kind::PathType {
                    self.walk(x);
                    continue;
                }
                let save = (self.uses.len(), self.diags.len(), self.missing.len());
                let old = std::mem::replace(&mut self.type_namespace, true);
                if self.path_type(x) == Def::Unresolved {
                    let names = self.segments(x);
                    let value = self.probe(&names, absolute_path(x), false);
                    if matches!(self.canonical(value), Def::Item(id) if self.w.item(id).kind == ItemKind::Macro)
                    {
                        self.take_back(save, &names);
                        self.type_namespace = false;
                        self.path_type(x);
                    }
                }
                self.type_namespace = old;
            }
        }
    }

    fn segments(&self, path: Node<'w>) -> Vec<Node<'w>> {
        path.children()
            .filter(|c| c.kind() == Kind::PathSeg)
            .filter_map(|seg| seg.children().find(|c| is_name(c.kind())))
            .collect()
    }

    fn block(&mut self, n: Node<'w>) {
        let scope = self.locals.len();
        let outer_block = self.in_block;
        self.in_block = true;
        // a declaration in a block is in scope throughout it
        for c in n.children() {
            if ItemKind::of(c.kind()).is_some()
                && let Some(name) = name_of(c)
            {
                self.type_namespace = ItemKind::of(c.kind()).is_some_and(is_type_like);
                if let Some((_, earlier)) = self.locals[scope..]
                    .iter()
                    .find(|(n, l)| *n == self.text(name) && l.type_namespace == self.type_namespace)
                {
                    self.error(
                        Diagnostic::new(
                            codes::DECLARED_TWICE,
                            format!("`{}` is declared twice", self.text(name)),
                            name.span(),
                            "a second declaration in this namespace",
                        )
                        .also(self.f.parsed.tree.node(earlier.decl).span(), "the first"),
                    );
                }
                self.bind(name, LocalKind::Nested);
                self.type_namespace = false;
            }
        }
        let explicit = self.organized;
        if explicit {
            let (imports, names) = BlockImports::resolve(
                self.w,
                self.id,
                n,
                scope,
                &self.locals[scope..],
                &self.blocks,
            );
            self.failed_imports.extend(imports.failed.iter().cloned());
            let traits = imports.method_traits(self.w, &self.locals[scope..]);
            if !traits.is_empty() {
                self.block_traits.push((n.span(), traits));
            }
            self.diags.extend(names.diags);
            self.uses.extend(&names.uses);
            self.used_imports.extend(names.used_imports);
            self.blocks.push(imports);
        }
        self.children(n);
        if explicit && let Some(imports) = self.blocks.pop() {
            // U1: the block's entries that nothing in it used
            if !self.w.beside_std(self.id) {
                imports.report_unused(self.w, n.span(), &mut self.diags, &mut self.trait_imports);
            }
        }
        self.leave(scope);
        self.in_block = outer_block;
    }

    /// A splice in a method's parameter list denotes a macro value. A
    /// splice of that same binding in the method denotes the parameter.
    /// Keep the original edge on the binder itself so the staged checker
    /// can validate Var<T> and the receiver mode. Never bind by display name.
    fn quoted_parameters(&mut self, template: Node<'w>, from: usize) {
        let uses = &mut self.uses[from..];
        let token = |site: Node<'w>| {
            let path = site.child(Kind::PathExpr)?;
            let name = path.only_child()?.only_child()?;
            (name.kind() == Kind::Ident).then_some(name.index())
        };
        for method in template.subtree().filter(|n| n.kind() == Kind::FnItem) {
            let Some(params) = method.child(Kind::Params) else {
                continue;
            };
            let mut handles = Vec::new();
            for param in params.children() {
                let kind = match param.kind() {
                    Kind::SelfParam => LocalKind::SelfValue,
                    Kind::Param => LocalKind::Param,
                    _ => continue,
                };
                let Some(decl) = param.child(Kind::Splice).and_then(token) else {
                    continue;
                };
                if let Some(Def::Local(l)) = uses.iter().find(|u| u.at == decl).map(|u| u.def)
                    && l.kind == LocalKind::Let
                    && l.decl < template.index()
                {
                    handles.push((
                        l.decl,
                        Local {
                            decl,
                            kind,
                            type_namespace: false,
                        },
                    ));
                }
            }
            if handles.is_empty() {
                continue;
            }
            for u in uses
                .iter_mut()
                .filter(|u| (params.end_index()..method.end_index()).contains(&u.at))
            {
                let Def::Local(l) = u.def else { continue };
                let Some((_, local)) = handles.iter().find(|(orig, _)| *orig == l.decl) else {
                    continue;
                };
                // Only a whole variable splice is placed. The operand of a
                // computed splice, such as $(helper(x)), still uses the macro value.
                let name = self.w.file(self.id).parsed.tree.node(u.at);
                let site = name
                    .parent()
                    .and_then(|p| p.parent())
                    .and_then(|p| p.parent());
                if let Some(splice) = site
                    && splice.kind() == Kind::Splice
                    && token(splice) == Some(u.at)
                {
                    u.def = Def::Local(*local);
                }
            }
        }
    }

    fn walk(&mut self, n: Node<'w>) {
        match n.kind() {
            k if k.is_token() => {}
            Kind::Error
            | Kind::Attr
            | Kind::Vis
            | Kind::UseItem
            | Kind::TrustedNote
            | Kind::OpenMark => {}
            Kind::AssumeExpr => {
                let diagnostic = if let Some((declaration, marker)) = self.trusted_body {
                    self.owned_assumptions.push(crate::AssumptionSite {
                        expression: n.index(),
                        declaration,
                        marker,
                    });
                    let note = self.f.parsed.tree.node(marker).span();
                    Diagnostic::new(
                        codes::TRUSTED_DECLARATION,
                        "this compiler cannot yet admit a trusted proof assumption",
                        n.span(),
                        "no checked Core assumption site is available",
                    )
                    .also(note, "the enclosing function declares its trust here")
                } else {
                    Diagnostic::new(
                        codes::TRUSTED_DECLARATION,
                        "`assume!` requires an explicitly trusted function body",
                        n.span(),
                        "this site has no enclosing trust declaration for its body",
                    )
                };
                self.error(diagnostic);
                self.children(n);
            }
            Kind::Block => self.block(n),
            Kind::TemplateExpr
                if n.children()
                    .any(|c| matches!(c.kind(), Kind::ImplItem | Kind::FnItem)) =>
            {
                // Member bodies belong to the quoted implementation.
                // The enclosing macro block does not own them as locals.
                let from = self.local_functions.len();
                let uses = self.uses.len();
                for child in n.children() {
                    // The method can be assembled separately from its
                    // impl. Its receiver supplies Self only in this
                    // fragment. Placement checks the enclosing impl.
                    let before = self.in_container;
                    if child.kind() == Kind::FnItem
                        && child
                            .child(Kind::Params)
                            .is_some_and(|p| p.child(Kind::SelfParam).is_some())
                    {
                        self.in_container = true;
                    }
                    self.walk(child);
                    self.in_container = before;
                }
                self.local_functions.truncate(from);
                self.quoted_parameters(n, uses);
            }
            Kind::ForeignBlock => self.header(n, DeclarationSite::BlockHeader),
            k if ItemKind::of(k).is_some() || k == Kind::ImplItem => {
                // a declaration inside a block
                self.declaration(n, DeclarationSite::Block);
            }
            Kind::QualifiedExpr | Kind::QualifiedType => {
                let mut interface = Def::Unresolved;
                let mut after_as = false;
                let mut member = None;
                let kind = if n.kind() == Kind::QualifiedExpr {
                    Kind::FnItem
                } else {
                    Kind::TypeItem
                };
                for child in n.children() {
                    match child.kind() {
                        Kind::As => after_as = true,
                        Kind::PathType if after_as => {
                            let old = self.type_namespace;
                            self.type_namespace = true;
                            interface = self.path_type(child);
                            self.type_namespace = old;
                            after_as = false;
                        }
                        Kind::Ident => {
                            self.used(child, Def::Member);
                            member = Some(child);
                        }
                        Kind::GenericArgs => {
                            let spaces = member.map_or_else(Arc::default, |name| {
                                self.qualified_argument_namespaces(interface, name, kind)
                            });
                            self.arguments_in(child, &spaces);
                        }
                        _ if !child.is_token() => self.walk(child),
                        _ => {}
                    }
                }
            }
            Kind::PathExpr | Kind::PathType => {
                let old = self.type_namespace;
                self.type_namespace = n.kind() != Kind::PathExpr;
                let def = self.path_type(n);
                self.type_namespace = old;
                if let Some(mark) = proverb_syntax::const_mark(n) {
                    self.const_mark(mark, def);
                }
            }
            Kind::CallExpr => {
                for c in n.children() {
                    if c.kind() == Kind::PathExpr {
                        self.callee(c);
                    } else {
                        self.walk(c);
                    }
                }
            }
            Kind::TakeExpr => {
                for child in n.children().filter(|n| !n.is_token()) {
                    let parts: Vec<_> = if child.kind() == Kind::CallExpr {
                        child.children().filter(|n| !n.is_token()).collect()
                    } else {
                        vec![child]
                    };
                    for part in parts {
                        if part.kind() == Kind::PathExpr {
                            let old = self.type_namespace;
                            self.type_namespace = true;
                            self.path_type(part);
                            self.type_namespace = old;
                        } else {
                            self.walk(part);
                        }
                    }
                }
            }
            Kind::WitnessExpr => {
                for c in n.children() {
                    if c.kind() == Kind::Ident {
                        let def = self.lookup(c);
                        self.used(c, def);
                    } else {
                        self.walk(c);
                    }
                }
            }
            Kind::TupleType if n.child(Kind::Param).is_some() => {
                // a named component is seen by the types after it, and
                // nowhere else (`types.tuple.dependent`)
                let scope = self.locals.len();
                self.params(n, LocalKind::Component);
                self.leave(scope);
            }
            Kind::FnType => {
                // only `gives` sees the names of the result (`fn.pointer`)
                let mut arrow = false;
                let (named, rest): (Vec<_>, Vec<_>) = n.children().partition(|c| {
                    arrow |= c.kind() == Kind::Arrow;
                    c.kind() == Kind::Gives
                        || arrow && c.kind() == Kind::TupleType && c.child(Kind::Param).is_some()
                });
                rest.into_iter().for_each(|c| self.walk(c));
                let scope = self.locals.len();
                for c in named {
                    match c.kind() {
                        Kind::Gives => self.walk(c),
                        _ => self.params(c, LocalKind::Component),
                    }
                }
                self.leave(scope);
            }
            Kind::ProofType => {
                for c in n.children() {
                    if c.kind() == Kind::PathType {
                        let old = self.type_namespace;
                        self.type_namespace = false;
                        self.path_type(c);
                        self.type_namespace = old;
                    } else {
                        self.walk(c);
                    }
                }
            }
            Kind::AsmExpr => {
                // The names in the braces are registers and instructions,
                // which are not resolved yet. The inputs are ordinary code.
                self.error(
                    Diagnostic::new(
                        codes::NOT_YET,
                        "`asm` blocks are not supported yet",
                        n.children().next().map_or(n.span(), |asm| asm.span()),
                        "the compiler reads this block and cannot compile it yet",
                    )
                    .note("only its syntax has been checked"),
                );
                for input in n
                    .child(Kind::AsmInputs)
                    .into_iter()
                    .flat_map(|l| l.children())
                {
                    for value in input.children().filter(|c| !c.is_token()) {
                        self.walk(value);
                    }
                }
            }
            Kind::StructExpr => {
                for c in n.children() {
                    if c.kind() == Kind::PathExpr {
                        let old = self.type_namespace;
                        self.type_namespace = true;
                        self.path_type(c);
                        self.type_namespace = old;
                    } else {
                        self.walk(c);
                    }
                }
            }
            Kind::FieldInit => {
                // A computed label and the expression after its colon
                // are separate uses, even for `$f: $me.$f`.
                let mut values = n
                    .children()
                    .filter(|c| !c.is_token() && c.kind() != Kind::Attr);
                if let Some(first) = values.next() {
                    self.walk(first);
                    if first.kind() == Kind::Splice {
                        for value in values {
                            self.walk(value);
                        }
                    }
                } else if let Some(name) = n.child(Kind::Ident) {
                    // A shorthand initializer reads the local of that name.
                    let def = self.lookup(name);
                    self.used(name, def);
                }
            }
            Kind::LetStmt => {
                // the value and the type do not see what the `let` binds
                for c in n.children() {
                    if !is_pattern(c.kind()) && c.kind() != Kind::PermBinds {
                        self.walk(c);
                    }
                }
                let group = self.locals.len();
                for c in n.children() {
                    if is_pattern(c.kind()) {
                        self.pattern(c, group);
                    } else if c.kind() == Kind::Ident {
                        // `h: let p = e else { .. };` (`ops.match.named.let`)
                        self.bind_group(group, c, LocalKind::Held);
                    } else if c.kind() == Kind::PermBinds {
                        self.perm_binds(c, group);
                    }
                }
            }
            Kind::UsingExpr | Kind::ForExpr => {
                // Only the body sees this pattern, and a `using` block's
                // key. The head can be a block too. A loop's `gives` sees
                // only what is in scope before the loop (`ops.loop.gives`).
                let mut expressions = n.children().filter(|c| {
                    !c.is_token()
                        && !is_pattern(c.kind())
                        && !matches!(c.kind(), Kind::UsingKey | Kind::PermBinds | Kind::Gives)
                });
                if let Some(head) = expressions.next() {
                    self.walk(head);
                }
                if let Some(g) = n.child(Kind::Gives) {
                    self.walk(g);
                }
                let scope = self.locals.len();
                // `for x # (st) in ..`: the step's proof, in the body and
                // the `else` block only (`ops.for.place`)
                if let Some(c) = n.child(Kind::PermBinds) {
                    self.perm_binds(c, scope);
                }
                let keys = n.children().filter(|c| c.kind() == Kind::UsingKey);
                for pattern in keys
                    .flat_map(|k| k.children())
                    .chain(n.children())
                    .filter(|c| is_pattern(c.kind()))
                {
                    self.pattern(pattern, scope);
                }
                for body in expressions {
                    self.walk(body);
                }
                self.leave(scope);
            }
            Kind::IfExpr | Kind::WhileExpr => self.conditional(n),
            Kind::BinExpr if self.chain_operator(n).is_some() => self.chain(n),
            Kind::NamedCond => {
                self.misplaced_name(n, false);
                self.children(n);
            }
            Kind::LetExpr => {
                // a `let` link: its value sees what the links before it
                // bind; its pattern binds for those after it, which may
                // hide its names
                for c in n
                    .children()
                    .filter(|c| !is_pattern(c.kind()) && c.kind() != Kind::PermBinds)
                {
                    self.walk(c);
                }
                let group = self.locals.len();
                for c in n.children().filter(|c| is_pattern(c.kind())) {
                    self.pattern(c, group);
                }
                // `let p # (st) = e`: its call's proofs (`ops.for.place`)
                if let Some(c) = n.child(Kind::PermBinds) {
                    self.perm_binds(c, group);
                }
            }
            Kind::MatchArm => {
                // `h: p if g =>`: `h` proves the guard too, so it is in
                // scope in the body only (`ops.match.named`)
                let scope = self.locals.len();
                let mut proof = n.child(Kind::Ident);
                let mut group = self.begin_condition();
                if let Some(h) = proof {
                    self.condition_name(h);
                }
                for c in n.children() {
                    if c.kind() == Kind::FatArrow {
                        self.end_condition(group.take());
                        if let Some(h) = proof.take() {
                            self.bind_group(scope, h, LocalKind::Held);
                        }
                    }
                    if is_pattern(c.kind()) {
                        self.pattern(c, scope);
                    } else {
                        self.walk(c);
                    }
                }
                self.end_condition(group);
                self.leave(scope);
            }
            // `matches!(e, p if g)` (`logic.matches`): `p`'s names are in
            // scope in the guard only
            Kind::MatchesExpr => {
                let scope = self.locals.len();
                for c in n.children() {
                    if is_pattern(c.kind()) {
                        self.pattern(c, scope);
                    } else {
                        self.walk(c);
                    }
                }
                self.leave(scope);
            }
            Kind::ClosureExpr | Kind::QuantExpr | Kind::ClosureType => {
                let owner = self.trusted_body;
                if n.kind() == Kind::ClosureExpr {
                    self.trusted_body = None;
                }
                let scope = self.locals.len();
                for c in n.children() {
                    match c.kind() {
                        Kind::CaptureList => {
                            // Capture names refer to the environment before parameters bind.
                            for entry in c.children().filter(|e| e.kind() == Kind::Capture) {
                                self.captured(entry);
                            }
                        }
                        // what the method calls its own (`fn.closure.generics`)
                        Kind::Generics => {
                            self.no_defaults(c, "each call says what it stands for");
                            self.generics(c);
                            // Without a bound, a name of a value of the logic.
                            let unbound = c.children().filter(|p| p.child(Kind::Bounds).is_none());
                            for name in unbound.filter_map(|p| p.child(Kind::Ident)) {
                                let mut locals = self.locals[scope..].iter_mut();
                                if let Some((_, l)) = locals.find(|(_, l)| l.decl == name.index()) {
                                    l.type_namespace = false;
                                }
                            }
                        }
                        Kind::Params => self.params(c, LocalKind::Param),
                        // what each call supplies (`fn.closure.needs`)
                        Kind::Needs => self.contract(c),
                        Kind::Param | Kind::ClosureParam => {
                            if n.kind() == Kind::ClosureType && entry_has_bounds(c) {
                                self.error(
                                    Diagnostic::new(
                                        codes::TRAIT_VALUE_FORM,
                                        "a closure's parameter has one type",
                                        c.span(),
                                        "bounds, not one type",
                                    )
                                    .help("bounds between bars are the hidden types of a trait value, written `Any<|S: B| -> Body>`"),
                                );
                            }
                            self.children(c);
                            if let Some(name) = c.child(Kind::Ident) {
                                self.bind_group(scope, name, LocalKind::Param);
                            }
                        }
                        _ => self.walk(c),
                    }
                }
                self.trusted_body = owner;
                self.leave(scope);
            }
            Kind::FieldExpr | Kind::MethodCall => {
                // the name after the dot is a member: types decide it
                for c in n.children() {
                    if c.kind() == Kind::GenericArgs {
                        self.arguments_in(c, &[]);
                    } else {
                        self.walk(c);
                    }
                }
            }
            _ => self.children(n),
        }
    }
}

/// Whether `def` is the prelude's `Any` itself, whose type argument is the
/// form of `syntax.any.type`; an alias has its own arguments.
fn is_any_builtin(def: Def) -> bool {
    matches!(def, Def::Builtin(i) if (BUILTIN[i as usize].0, BUILTIN[i as usize].1) == names::ANY)
}

/// The paths of a list of bounds.
fn bound_paths<'w>(bounds: Node<'w>) -> impl Iterator<Item = Node<'w>> {
    bounds
        .children()
        .flat_map(|b| b.children())
        .filter(|b| b.kind() == Kind::PathType)
}

/// The paths of the bounds of an entry between a closure type's bars: one
/// type alone, or bounds (`syntax.any.type`).
fn entry_bound_paths<'w>(entry: Node<'w>) -> impl Iterator<Item = Node<'w>> {
    let alone = entry.child(Kind::PathType);
    let listed = entry.child(Kind::Bounds).into_iter().flat_map(bound_paths);
    alone.into_iter().chain(listed)
}

/// Whether an entry between a closure type's bars says more than one
/// type: a second bound, `?` or `!` before a path, or a binding.
fn entry_has_bounds(entry: Node<'_>) -> bool {
    entry.child(Kind::Bounds).is_some()
        || entry.child(Kind::PathType).is_some_and(|t| {
            t.children()
                .filter(|s| s.kind() == Kind::PathSeg)
                .flat_map(|s| s.children())
                .filter(|a| a.kind() == Kind::GenericArgs)
                .any(|a| a.child(Kind::TypeBinding).is_some())
        })
}

/// Whether a condition has a `let` link (`ops.match.let-chain`).
fn has_let_link(cond: Node<'_>) -> bool {
    match cond.kind() {
        Kind::LetExpr => true,
        Kind::BinExpr => cond.children().filter(|c| !c.is_token()).any(has_let_link),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    fn distance(a: &str, b: &str, limit: usize) -> Option<usize> {
        super::distances_from(a)(b, limit)
    }

    #[test]
    fn distances() {
        assert_eq!(distance("count", "cuont", 1), Some(1), "a swap is one slip");
        assert_eq!(distance("count", "coutn", 1), Some(1));
        assert_eq!(distance("count", "counter", 2), Some(2));
        assert_eq!(distance("count", "mount", 1), Some(1));
        assert_eq!(distance("count", "total", 1), None);
        assert_eq!(distance("abc", "abc", 0), Some(0));
        assert_eq!(distance("über", "uber", 1), Some(1));
        assert_eq!(distance("", "ab", 2), Some(2));
    }

    #[test]
    fn distance_rows_match_a_full_table() {
        fn table(a: &str, b: &str) -> usize {
            let a: Vec<_> = a.chars().collect();
            let b: Vec<_> = b.chars().collect();
            let mut d = vec![vec![0; b.len() + 1]; a.len() + 1];
            for (i, row) in d.iter_mut().enumerate() {
                row[0] = i;
            }
            for (j, cell) in d[0].iter_mut().enumerate() {
                *cell = j;
            }
            for i in 1..=a.len() {
                for j in 1..=b.len() {
                    d[i][j] = (d[i - 1][j] + 1)
                        .min(d[i][j - 1] + 1)
                        .min(d[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]));
                    if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                        d[i][j] = d[i][j].min(d[i - 2][j - 2] + 1);
                    }
                }
            }
            d[a.len()][b.len()]
        }

        // Independent storage checks row rotation across repeated characters,
        // transpositions, unequal lengths and the Unicode path.
        let mut words = vec![String::new()];
        let mut level = vec![String::new()];
        for _ in 0..4 {
            level = level
                .iter()
                .flat_map(|s| ['a', 'b', 'é'].map(|c| format!("{s}{c}")))
                .collect();
            words.extend(level.iter().cloned());
        }
        for a in &words {
            for b in &words {
                let expected = table(a, b);
                for limit in 0..=4 {
                    assert_eq!(
                        distance(a, b, limit),
                        (expected <= limit).then_some(expected),
                        "{a:?}, {b:?}, limit {limit}"
                    );
                }
            }
        }
    }
}
