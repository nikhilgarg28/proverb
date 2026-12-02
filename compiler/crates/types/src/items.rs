//! The signatures of the program's declarations, as types.
//!
//! Built once, before any body is checked, from the syntax trees and what
//! name resolution found; then only read.

use crate::codes;
use crate::ty::{FastMap, IntTy, Interner, Kind, Std, Store, Ty};
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, FileId, ItemId, ItemKind, LocalKind, Resolved, Vis};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Val,
    Shr,
    Mut,
}

impl Mode {
    pub fn written(self) -> &'static str {
        match self {
            Mode::Val => "by value",
            Mode::Shr => "by `&`",
            Mode::Mut => "by `&mut`",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GenericKind {
    Type,
    /// a logical parameter: `k: Lifetime`, `a: AllocId`
    Logical,
    Const,
}

#[derive(Clone, Debug)]
pub struct Generic {
    /// the token that declares it
    pub decl: u32,
    pub name: String,
    pub kind: GenericKind,
    /// `T: ?Discard`
    pub maybe_linear: bool,
    /// `T: Copy`
    pub copy: bool,
}

#[derive(Clone, Debug)]
pub struct FieldSig {
    pub name: String,
    pub ty: Ty,
    pub vis: Vis,
    pub span: Span,
    /// a proof, a permission or another logical value: no runtime data
    pub logical: bool,
    /// Proofs may be duplicated freely (`logic.prop`); permissions may not.
    pub proof: bool,
}

#[derive(Clone, Debug)]
pub struct VariantSig {
    pub name: String,
    pub payload: Vec<Ty>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AdtKind {
    Struct,
    Enum,
    Union,
}

#[derive(Clone, Debug)]
pub struct AdtSig {
    pub foreign: bool,
    pub item: ItemId,
    pub kind: AdtKind,
    pub name: String,
    pub file: FileId,
    pub generics: Vec<Generic>,
    pub fields: Vec<FieldSig>,
    pub variants: Vec<VariantSig>,
    /// declared `: Copy`, `: !Discard`, `: Logical`
    pub copy: bool,
    pub not_discard: bool,
    pub logical: bool,
    /// where the class is written, or the name if it is not
    pub class_span: Span,
}

#[derive(Clone, Debug)]
pub struct ParamSig {
    pub name: String,
    pub decl: u32,
    pub mode: Mode,
    pub ty: Ty,
    /// where the parameter's type is written
    pub span: Span,
    /// declared `mut`
    pub mutable: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FnId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ImplId(pub u32);

#[derive(Clone, Debug)]
pub struct FnSig {
    pub name: String,
    pub file: FileId,
    /// the declaration in the file's tree
    pub node: u32,
    pub name_span: Span,
    pub vis: Vis,
    pub visibility_file: FileId,
    /// the generic parameters in scope: an `impl`'s, then the function's
    pub generics: Vec<Generic>,
    /// `self`, `&self` or `&mut self`, and the token of `self`
    pub receiver: Option<(Mode, u32)>,
    pub params: Vec<ParamSig>,
    /// the result's type, whatever mode it is returned with: an accessor's
    /// body ends in a place of that type
    pub ret: Ty,
    /// `-> &T` and `-> &mut T` make the function an accessor
    pub ret_mode: Mode,
    /// where the result type is written
    pub ret_span: Option<Span>,
    pub logic: bool,
    pub owner: Option<ImplId>,
}

#[derive(Clone, Debug)]
pub struct ImplSig {
    pub file: FileId,
    pub node: u32,
    pub self_ty: Ty,
    /// the trait implemented, as resolution found it, and how it is
    /// written
    pub interface: Option<(Def, String)>,
    pub methods: Vec<FnId>,
}

#[derive(Default)]
pub struct Sigs {
    pub target: proverb_target::Target,
    /// Resolved targets of nongeneric extern aliases, for checking/publication.
    pub foreign_aliases: FastMap<ItemId, Ty>,
    pub interner: Interner,
    pub adts: FastMap<ItemId, AdtSig>,
    pub fns: Vec<FnSig>,
    pub fn_of_item: FastMap<ItemId, FnId>,
    pub local_fns: FastMap<(FileId, u32), FnId>,
    pub impls: Vec<ImplSig>,
    /// constants and statics
    pub values: FastMap<ItemId, Ty>,
    /// the impls whose type is an ADT of the program, by the ADT
    pub impls_of: FastMap<ItemId, Vec<ImplId>>,
    pub integer_methods: FastMap<IntTy, FastMap<String, Vec<FnId>>>,
    /// the names of the functions each trait of the program declares
    pub interface_fns: FastMap<ItemId, Vec<String>>,
    /// each type alias, by where it is declared
    pub aliases: FastMap<ItemId, (FileId, u32)>,
    /// the errors found in declarations, with their files
    pub diags: Vec<(FileId, Diagnostic)>,
}

/// The logical types of the standard library: a generic parameter bounded
/// by one is a logical parameter, and a field of one holds no data.
const LOGICAL_STD: &[&str] = &[
    "Nat", "Int", "Prop", "Seq", "Set", "Lifetime", "AllocId", "Addr", "Loc", "Bool",
];

/// The name of a name of `std` declared with no source, what it is, and
/// whether it is declared by rule (`mod.std.builtin`) rather than still to
/// be written.
pub(crate) fn std_name(def: Option<Def>) -> Option<(&'static str, Standing, bool)> {
    match def? {
        Def::Builtin(i) => {
            let (name, _, standing) = BUILTIN[i as usize];
            Some((name, standing, true))
        }
        Def::Planned(i) => {
            let (name, _, standing) = PLANNED[i as usize];
            Some((name, standing, false))
        }
        _ => None,
    }
}

/// What is needed to read a file's declarations.
pub(crate) struct Reader<'r> {
    pub resolved: &'r Resolved,
}

impl<'r> Reader<'r> {
    pub fn text(&self, file: FileId) -> &'r str {
        &self.resolved.world.file(file).text
    }

    pub fn tree(&self, file: FileId) -> &'r proverb_syntax::Tree {
        &self.resolved.world.file(file).parsed.tree
    }

    /// What the name at a token refers to.
    pub fn def(&self, file: FileId, tok: u32) -> Option<Def> {
        let uses = &self.resolved.files[file.0 as usize].uses;
        uses.binary_search_by_key(&tok, |u| u.at)
            .ok()
            .map(|i| uses[i].def)
    }
}

/// The name token of each segment of a path.
pub(crate) fn segments(path: Node<'_>) -> Vec<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .filter_map(|seg| {
            seg.children()
                .find(|c| matches!(c.kind(), K::Ident | K::SelfLower | K::SelfUpper))
        })
        .collect()
}

/// The name of the last segment of a path, found without collecting the
/// others.
pub(crate) fn last_segment(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()?
        .children()
        .find(|c| matches!(c.kind(), K::Ident | K::SelfLower | K::SelfUpper))
}

/// The generic arguments written on the last segment of a path.
pub(crate) fn last_args(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .last()
        .and_then(|seg| seg.child(K::GenericArgs))
}

pub(crate) struct Lower<'a, 'r, S: Store> {
    pub reader: &'a Reader<'r>,
    pub interner: &'a mut S,
    pub file: FileId,
    pub generics: &'a [Generic],
    pub self_ty: Option<Ty>,
    pub diags: &'a mut Vec<(FileId, Diagnostic)>,
    pub aliases: &'a FastMap<ItemId, (FileId, u32)>,
    /// aliases being expanded, against a cycle
    pub expanding: Vec<ItemId>,
}

impl<'a, 'r, S: Store> Lower<'a, 'r, S> {
    fn mk(&mut self, k: Kind) -> Ty {
        self.interner.mk(k)
    }

    fn unknown(&mut self) -> Ty {
        self.mk(Kind::Unknown)
    }

    fn error(&mut self, d: Diagnostic) -> Ty {
        self.diags.push((self.file, d));
        self.mk(Kind::Error)
    }

    pub fn ty(&mut self, n: Node<'r>) -> Ty {
        let text = self.reader.text(self.file);
        match n.kind() {
            K::PathType => self.path(n),
            K::TupleType => {
                let parts: Vec<Ty> = n
                    .children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.ty(c))
                    .collect();
                let l = self.interner.mk_list(&parts);
                self.mk(Kind::Tuple(l))
            }
            K::ArrayType => {
                let elem = n
                    .children()
                    .find(|c| !c.is_token() && c.kind() != K::Lit && c.kind() != K::PathExpr);
                let elem = match elem {
                    Some(c) => self.ty(c),
                    None => self.unknown(),
                };
                let len = n
                    .children()
                    .filter(|c| c.kind() == K::Lit)
                    .last()
                    .and_then(|l| l.child(K::Int))
                    .and_then(|i| crate::check::int_value(i.text(text)))
                    .and_then(|(v, _)| u64::try_from(v).ok());
                self.mk(Kind::Array(elem, len))
            }
            K::SliceType => {
                let elem = match n.children().find(|c| !c.is_token()) {
                    Some(c) => self.ty(c),
                    None => self.unknown(),
                };
                self.mk(Kind::Slice(elem))
            }
            K::RefType => {
                let amp = n.children().next().map_or(n.span(), |a| a.span());
                let mutable = n.child(K::Mut).is_some();
                let d = Diagnostic::new(
                    codes::MODE_IN_TYPE,
                    format!(
                        "`{}` is a mode, and cannot be part of a type",
                        if mutable { "&mut" } else { "&" }
                    ),
                    amp,
                    "a mode inside a type",
                )
                .note("`&` and `&mut` mark how a parameter or a result is passed; no type contains a borrow, so a local, a field or a type argument cannot have one")
                .help("a reference that is a value is a library type, such as `Ref<k, T>`");
                self.error(d)
            }
            // logical types, function pointers, closures: not this stage's
            K::ProofType | K::FnType | K::ClosureType | K::ArrowType | K::QualifiedType => {
                self.unknown()
            }
            _ => self.unknown(),
        }
    }

    fn args(&mut self, path: Node<'r>) -> Vec<Ty> {
        match last_args(path) {
            Some(args) => args
                .children()
                .filter(|c| !c.is_token())
                .map(|c| match c.kind() {
                    K::PathType
                    | K::TupleType
                    | K::ArrayType
                    | K::SliceType
                    | K::RefType
                    | K::ProofType
                    | K::FnType
                    | K::ClosureType
                    | K::QualifiedType => self.ty(c),
                    // a literal or an expression: a const or logical argument
                    _ => self.unknown(),
                })
                .collect(),
            None => Vec::new(),
        }
    }

    fn path(&mut self, n: Node<'r>) -> Ty {
        let Some(last) = last_segment(n) else {
            return self.unknown();
        };
        let def = self.reader.def(self.file, last.index());
        let text = self.reader.text(self.file);
        match def {
            Some(Def::Builtin(i)) if BUILTIN[i as usize].1 == "prim" => {
                let name = BUILTIN[i as usize].0;
                let k = match name {
                    "bool" => Kind::Bool,
                    "char" => Kind::Char,
                    "str" => Kind::Str,
                    "f32" => Kind::Float(32),
                    "f64" => Kind::Float(64),
                    _ => match IntTy::from_name(name) {
                        Some(t) => Kind::Int(t),
                        None => Kind::Unknown,
                    },
                };
                self.mk(k)
            }
            Some(Def::Builtin(i)) if BUILTIN[i as usize].0 == "Ptr" => {
                let s = Std::Ptr;
                let mut args = self.args(n);
                args.resize_with(s.params(), || self.interner.mk(Kind::Unknown));
                let l = self.interner.mk_list(&args);
                self.mk(Kind::Std(s, l))
            }
            Some(Def::Builtin(_)) | Some(Def::Planned(_)) => {
                // walk the arguments for their errors
                self.args(n);
                self.unknown()
            }
            Some(Def::Item(id)) => {
                let item = self.reader.resolved.world.item(id);
                match item.kind {
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union => {
                        let args = self.args(n);
                        let wanted = generics_of(self.reader, id).len();
                        let mut args = args;
                        if args.len() != wanted && !args.is_empty() {
                            let d = Diagnostic::new(
                                codes::WRONG_COUNT,
                                format!(
                                    "`{}` takes {wanted} generic argument{}, and {} {} given",
                                    item.name,
                                    if wanted == 1 { "" } else { "s" },
                                    args.len(),
                                    if args.len() == 1 { "is" } else { "are" }
                                ),
                                last_args(n).map_or(last.span(), |a| a.span()),
                                format!("{} here", args.len()),
                            );
                            self.diags.push((self.file, d));
                        }
                        args.resize_with(wanted, || self.interner.mk(Kind::Unknown));
                        args.truncate(wanted);
                        let l = self.interner.mk_list(&args);
                        self.mk(Kind::Adt(id, l))
                    }
                    ItemKind::Type => self.alias(id, n),
                    // permissions and propositions are logical
                    ItemKind::Perm | ItemKind::Prop | ItemKind::Interface => self.unknown(),
                    ItemKind::Fn | ItemKind::Const | ItemKind::Static => {
                        let d = Diagnostic::new(
                            codes::NOT_A_VALUE,
                            format!(
                                "`{}` is a {}, where a type is needed",
                                item.name,
                                item.kind.noun()
                            ),
                            last.span(),
                            "not a type",
                        );
                        self.error(d)
                    }
                }
            }
            Some(Def::Local(local)) if local.kind == LocalKind::Generic => {
                match self.generics.iter().position(|g| g.decl == local.decl) {
                    Some(i) if self.generics[i].kind == GenericKind::Type => {
                        self.mk(Kind::Param(i as u32))
                    }
                    _ => self.unknown(),
                }
            }
            Some(Def::SelfType) => self.self_ty.unwrap_or_else(|| self.unknown()),
            Some(Def::Unresolved) => self.mk(Kind::Error),
            _ => {
                let _ = text;
                self.unknown()
            }
        }
    }

    /// `type Name<..> = T;`, expanded where it is used.
    fn alias(&mut self, id: ItemId, at: Node<'r>) -> Ty {
        let Some(&(file, node)) = self.aliases.get(&id) else {
            return self.unknown();
        };
        if self.expanding.contains(&id) {
            let name = self.reader.resolved.world.item(id).name.clone();
            let d = Diagnostic::new(
                codes::ALIAS_CYCLE,
                format!("the type `{name}` is defined in terms of itself"),
                at.span(),
                format!("expanding this needs `{name}` again"),
            );
            return self.error(d);
        }
        let args = self.args(at);
        let decl = self.reader.tree(file).node(node);
        let Some(target) = decl.children().find(|c| {
            !c.is_token() && !matches!(c.kind(), K::Generics | K::Vis | K::Attr | K::Bounds)
        }) else {
            return self.unknown();
        };
        let generics = read_generics(self.reader, file, decl, &[]);
        self.expanding.push(id);
        let mut inner = Lower {
            reader: self.reader,
            interner: &mut *self.interner,
            file,
            generics: &generics,
            self_ty: None,
            diags: &mut *self.diags,
            aliases: self.aliases,
            expanding: std::mem::take(&mut self.expanding),
        };
        let ty = inner.ty(target);
        self.expanding = inner.expanding;
        self.expanding.pop();
        // the alias's parameters are its arguments here
        self.interner.subst(ty, &args)
    }
}

fn logical_bound(reader: &Reader<'_>, mut def: Def) -> bool {
    let mut seen = Vec::new();
    loop {
        match def {
            Def::Builtin(_) | Def::Planned(_) => {
                return std_name(Some(def)).is_some_and(|(n, _, _)| LOGICAL_STD.contains(&n));
            }
            Def::Local(l) => return l.kind == proverb_resolve::LocalKind::Generic,
            Def::Item(id) => {
                if seen.contains(&id) {
                    return false;
                }
                seen.push(id);
                let it = reader.resolved.world.item(id);
                if it.kind != ItemKind::Type {
                    return declared_class(reader, id).2;
                }
                let Some(target) = reader
                    .tree(it.file)
                    .node(it.node)
                    .child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|n| reader.def(it.file, n.index()))
                else {
                    return false;
                };
                def = target;
            }
            _ => return false,
        }
    }
}

/// The generic parameters of a declaration, after those of `outer`.
pub(crate) fn read_generics(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    outer: &[Generic],
) -> Vec<Generic> {
    let text = reader.text(file);
    let mut out = outer.to_vec();
    let Some(g) = decl.child(K::Generics) else {
        return out;
    };
    for p in g.children() {
        let Some(name) = p.child(K::Ident) else {
            continue;
        };
        let mut generic = Generic {
            decl: name.index(),
            name: name.text(text).to_string(),
            kind: if p.kind() == K::ConstParam {
                GenericKind::Const
            } else {
                GenericKind::Type
            },
            maybe_linear: false,
            copy: false,
        };
        if p.kind() == K::GenericParam
            && let Some(bounds) = p.child(K::Bounds)
        {
            for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
                let question = bound.child(K::Question).is_some();
                let Some(path) = bound.child(K::PathType) else {
                    continue;
                };
                let Some(last) = last_segment(path) else {
                    continue;
                };
                let name = last.text(text);
                let def = reader.def(file, last.index());
                match def {
                    Some(Def::Builtin(_)) | Some(Def::Planned(_)) => {
                        let std = std_name(def).map_or("", |(n, _, _)| n);
                        if LOGICAL_STD.contains(&std) {
                            generic.kind = GenericKind::Logical;
                        } else if std == "Discard" && question {
                            generic.maybe_linear = true;
                        } else if std == "Copy" {
                            generic.copy = true;
                        }
                    }
                    Some(d) if logical_bound(reader, d) => generic.kind = GenericKind::Logical,
                    _ => {
                        let _ = name;
                    }
                }
            }
        }
        out.push(generic);
    }
    out
}

fn generics_of(reader: &Reader<'_>, id: ItemId) -> Vec<Generic> {
    let item = reader.resolved.world.item(id);
    let decl = reader.tree(item.file).node(item.node);
    read_generics(reader, item.file, decl, &[])
}

/// What the class of a struct, enum or union says: `Copy`, `!Discard`,
/// `Logical`; and where the class is written.
pub(crate) fn declared_class(reader: &Reader<'_>, id: ItemId) -> (bool, bool, bool, Option<Span>) {
    let item = reader.resolved.world.item(id);
    let decl = reader.tree(item.file).node(item.node);
    let (mut copy, mut not_discard, mut logical) = (false, false, false);
    let Some(bounds) = decl.child(K::Bounds) else {
        return (false, false, false, None);
    };
    for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
        let bang = bound.child(K::Bang).is_some();
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        match last_segment(path)
            .and_then(|n| reader.def(item.file, n.index()))
            .and_then(|d| std_name(Some(d)))
            .map(|(name, _, _)| name)
        {
            Some("Copy") => copy = true,
            Some("Discard") if bang => not_discard = true,
            Some("Logical") => logical = true,
            _ => {}
        }
    }
    (copy, not_discard, logical, Some(bounds.span()))
}

/// The mode a parameter's or a result's type node is written with, and the
/// node of the type itself.
pub(crate) fn mode_of(n: Node<'_>) -> (Mode, Option<Node<'_>>) {
    if n.kind() == K::RefType {
        let mode = if n.child(K::Mut).is_some() {
            Mode::Mut
        } else {
            Mode::Shr
        };
        (mode, n.children().find(|c| !c.is_token()))
    } else {
        (Mode::Val, Some(n))
    }
}

fn is_type_node(k: K) -> bool {
    matches!(
        k,
        K::PathType
            | K::RefType
            | K::ProofType
            | K::ArrayType
            | K::SliceType
            | K::TupleType
            | K::FnType
            | K::ClosureType
            | K::ArrowType
            | K::QualifiedType
    )
}

/// Whether a type node is logical: a proof, or a name of a logical type.
fn logical_type_node(reader: &Reader<'_>, file: FileId, n: Node<'_>) -> bool {
    match n.kind() {
        K::ProofType => true,
        K::PathType => {
            let Some(last) = last_segment(n) else {
                return false;
            };
            let def = reader.def(file, last.index());
            match def {
                Some(Def::Builtin(_)) | Some(Def::Planned(_)) => {
                    std_name(def).is_some_and(|(name, standing, _)| {
                        LOGICAL_STD.contains(&name) || standing == Standing::Family
                    })
                }
                Some(Def::Item(id)) => {
                    let item = reader.resolved.world.item(id);
                    match item.kind {
                        ItemKind::Perm | ItemKind::Prop => true,
                        ItemKind::Struct | ItemKind::Enum => declared_class(reader, id).2,
                        _ => false,
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Read the signatures of every declaration of the packages: each file's
/// on its own, on `threads` threads, then put together in the order of the
/// files.
pub(crate) fn collect(resolved: &Resolved, threads: usize) -> Sigs {
    let world = &resolved.world;
    let aliases: FastMap<ItemId, (FileId, u32)> = world
        .items
        .iter()
        .enumerate()
        .filter(|(_, i)| i.kind == ItemKind::Type)
        .map(|(n, i)| (ItemId(n as u32), (i.file, i.node)))
        .collect();
    let mut items_of: Vec<Vec<ItemId>> = vec![Vec::new(); world.files.len()];
    for (n, item) in world.items.iter().enumerate() {
        items_of[item.file.0 as usize].push(ItemId(n as u32));
    }
    // runs of files, a few for each thread, so that each run is worth an
    // interner of its own
    let threads = match threads {
        0 => std::thread::available_parallelism().map_or(1, |t| t.get()),
        t => t,
    };
    let runs = (threads * 4).min(world.files.len()).max(1);
    let per = world.files.len().div_ceil(runs).max(1);
    let parts = proverb_resolve::in_parallel(runs, threads, |r| {
        let mut sigs = Sigs::default();
        let start = (r * per).min(world.files.len());
        for (i, items) in items_of.iter().enumerate().skip(start).take(per) {
            collect_file(&mut sigs, resolved, &aliases, items, FileId(i as u32));
        }
        sigs
    });
    let mut sigs = merge(parts, aliases);
    let reader = Reader { resolved };
    let mut ids: Vec<_> = sigs.aliases.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    for id in ids {
        let (file, node) = sigs.aliases[&id];
        let decl = reader.tree(file).node(node);
        if decl.child(K::Extern).is_none() || decl.child(K::Generics).is_some() {
            continue;
        }
        let Some(target) = decl.children().find(|n| is_type_node(n.kind())) else {
            continue;
        };
        let mut lower = Lower {
            reader: &reader,
            interner: &mut sigs.interner,
            file,
            generics: &[],
            self_ty: None,
            diags: &mut sigs.diags,
            aliases: &sigs.aliases,
            expanding: Vec::new(),
        };
        let target = lower.ty(target);
        sigs.foreign_aliases.insert(id, target);
    }
    sigs
}

/// Add the signatures of one file to `sigs`.
fn collect_file(
    sigs: &mut Sigs,
    resolved: &Resolved,
    aliases: &FastMap<ItemId, (FileId, u32)>,
    items: &[ItemId],
    file_id: FileId,
) {
    let reader = Reader { resolved };
    let world = &resolved.world;

    // structs, enums and unions
    for &id in items {
        let item = world.item(id);
        let kind = match item.kind {
            ItemKind::Struct => AdtKind::Struct,
            ItemKind::Enum => AdtKind::Enum,
            ItemKind::Union => AdtKind::Union,
            _ => continue,
        };
        let file = item.file;
        let tree = reader.tree(file);
        let text = reader.text(file);
        let decl = tree.node(item.node);
        let generics = read_generics(&reader, file, decl, &[]);
        let (copy, not_discard, logical, class_span) = declared_class(&reader, id);
        let args: Vec<Ty> = (0..generics.len() as u32)
            .map(|i| sigs.interner.mk(Kind::Param(i)))
            .collect();
        let l = sigs.interner.mk_list(&args);
        let self_ty = sigs.interner.mk(Kind::Adt(id, l));
        let mut lower = Lower {
            reader: &reader,
            interner: &mut sigs.interner,
            file,
            generics: &generics,
            self_ty: Some(self_ty),
            diags: &mut sigs.diags,
            aliases,
            expanding: Vec::new(),
        };
        let mut fields = Vec::new();
        let mut variants = Vec::new();
        for c in decl.children() {
            match c.kind() {
                K::FieldList => {
                    for f in c.children().filter(|f| f.kind() == K::Field) {
                        let (Some(name), Some(tnode)) = (
                            f.child(K::Ident),
                            f.children().find(|x| is_type_node(x.kind())),
                        ) else {
                            continue;
                        };
                        let logical = logical_type_node(lower.reader, file, tnode);
                        fields.push(FieldSig {
                            name: name.text(text).to_string(),
                            ty: lower.ty(tnode),
                            vis: Vis::of(f, text),
                            span: name.span(),
                            logical,
                            proof: tnode.kind() == K::ProofType,
                        });
                    }
                }
                K::VariantList => {
                    for v in c.children().filter(|v| v.kind() == K::Variant) {
                        let Some(name) = v.child(K::Ident) else {
                            continue;
                        };
                        let payload = match v.child(K::TupleType) {
                            Some(t) => t
                                .children()
                                .filter(|x| !x.is_token())
                                .map(|x| lower.ty(x))
                                .collect(),
                            None => Vec::new(),
                        };
                        variants.push(VariantSig {
                            name: name.text(text).to_string(),
                            payload,
                            span: name.span(),
                        });
                    }
                }
                _ => {}
            }
        }
        sigs.adts.insert(
            id,
            AdtSig {
                foreign: decl.child(K::Extern).is_some(),
                item: id,
                kind,
                name: item.name.clone(),
                file,
                generics,
                fields,
                variants,
                copy,
                not_discard,
                logical,
                class_span: class_span.unwrap_or(item.name_span),
            },
        );
    }

    // the functions traits declare, by name
    for &id in items {
        let item = world.item(id);
        if item.kind != ItemKind::Interface {
            continue;
        }
        let decl = reader.tree(item.file).node(item.node);
        let text = reader.text(item.file);
        let names = decl
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|c| c.kind() == K::FnItem)
            .filter_map(|f| f.child(K::Ident))
            .map(|name| name.text(text).to_string())
            .collect();
        sigs.interface_fns.insert(id, names);
    }

    // constants and statics
    for &id in items {
        let item = world.item(id);
        if !matches!(item.kind, ItemKind::Const | ItemKind::Static) {
            continue;
        }
        let decl = reader.tree(item.file).node(item.node);
        let Some(tnode) = decl.children().find(|c| is_type_node(c.kind())) else {
            continue;
        };
        let mut lower = Lower {
            reader: &reader,
            interner: &mut sigs.interner,
            file: item.file,
            generics: &[],
            self_ty: None,
            diags: &mut sigs.diags,
            aliases,
            expanding: Vec::new(),
        };
        let ty = lower.ty(tnode);
        sigs.values.insert(id, ty);
    }

    // functions at the top of a file, those of C headers, and those of
    // `impl` blocks
    // the items of a file are in the order of the text
    let item_at = |node: u32| {
        items
            .binary_search_by_key(&node, |id| world.item(*id).node)
            .ok()
            .map(|i| items[i])
    };
    let root = reader.tree(file_id).root();
    for top in root.children() {
        let decls: Vec<Node<'_>> = match top.kind() {
            K::FnItem => vec![top],
            K::ForeignBlock => top
                .child(K::ItemList)
                .map(|l| l.children().filter(|c| c.kind() == K::FnItem).collect())
                .unwrap_or_default(),
            K::ImplItem => {
                implementation(&reader, sigs, aliases, file_id, top);
                continue;
            }
            _ => continue,
        };
        for decl in decls {
            let f = function(&reader, sigs, aliases, file_id, decl, &[], None, None);
            if let Some(item) = item_at(decl.index()) {
                sigs.fn_of_item.insert(item, f);
            }
        }
    }
    // Resolution already visits block-local declarations. Reuse its index
    // instead of walking every expression in every body a second time.
    for &node in &resolved.files[file_id.0 as usize].local_functions {
        let decl = reader.tree(file_id).node(node);
        let f = function(&reader, sigs, aliases, file_id, decl, &[], None, None);
        if let Some(name) = decl.child(K::Ident) {
            sigs.local_fns.insert((file_id, name.index()), f);
        }
    }
}

/// The signatures of the files, in their order, as one: each file's types
/// moved into one interner, and its functions and `impl` blocks numbered
/// after those of the files before it.
fn merge(parts: Vec<Sigs>, aliases: FastMap<ItemId, (FileId, u32)>) -> Sigs {
    let mut out = Sigs::default();
    for part in parts {
        let fn_base = out.fns.len() as u32;
        let impl_base = out.impls.len() as u32;
        let from = &part.interner;
        let mut memo = FastMap::default();
        let into = &mut out.interner;
        let mut mv = |t: Ty| into.import(from, t, &mut memo);
        let mut adts: Vec<(ItemId, AdtSig)> = part.adts.into_iter().collect();
        adts.sort_by_key(|(id, _)| id.0);
        for (id, mut adt) in adts {
            for f in &mut adt.fields {
                f.ty = mv(f.ty);
            }
            for v in &mut adt.variants {
                for t in &mut v.payload {
                    *t = mv(*t);
                }
            }
            out.adts.insert(id, adt);
        }
        for mut f in part.fns {
            for p in &mut f.params {
                p.ty = mv(p.ty);
            }
            f.ret = mv(f.ret);
            f.owner = f.owner.map(|o| ImplId(o.0 + impl_base));
            out.fns.push(f);
        }
        for mut imp in part.impls {
            imp.self_ty = mv(imp.self_ty);
            for m in &mut imp.methods {
                m.0 += fn_base;
            }
            out.impls.push(imp);
        }
        for (local, f) in part.local_fns {
            out.local_fns.insert(local, FnId(f.0 + fn_base));
        }
        for (item, f) in part.fn_of_item {
            out.fn_of_item.insert(item, FnId(f.0 + fn_base));
        }
        for (item, t) in part.values {
            let t = mv(t);
            out.values.insert(item, t);
        }
        out.interface_fns.extend(part.interface_fns);
        out.diags.extend(part.diags);
    }
    for (i, imp) in out.impls.iter().enumerate() {
        if let Kind::Adt(adt, _) = out.interner.global_kind(imp.self_ty) {
            out.impls_of.entry(adt).or_default().push(ImplId(i as u32));
        }
    }
    for imp in &out.impls {
        if let Kind::Int(t) = out.interner.global_kind(imp.self_ty) {
            for &f in &imp.methods {
                out.integer_methods
                    .entry(t)
                    .or_default()
                    .entry(out.fns[f.0 as usize].name.clone())
                    .or_default()
                    .push(f);
            }
        }
    }
    out.aliases = aliases;
    out
}

fn implementation(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &FastMap<ItemId, (FileId, u32)>,
    file: FileId,
    n: Node<'_>,
) {
    let text = reader.text(file);
    let generics = read_generics(reader, file, n, &[]);
    let paths: Vec<Node<'_>> = n.children().filter(|c| c.kind() == K::PathType).collect();
    let implements = n.child(K::For).is_some();
    let (iface, ty_node) = match (implements, paths.as_slice()) {
        (true, [i, t, ..]) => (Some(*i), Some(*t)),
        (false, [t, ..]) => (None, Some(*t)),
        _ => (None, None),
    };
    let mut lower = Lower {
        reader,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        self_ty: None,
        diags: &mut sigs.diags,
        aliases,
        expanding: Vec::new(),
    };
    let self_ty = match ty_node {
        Some(t) => lower.ty(t),
        None => lower.interner.mk(Kind::Unknown),
    };
    let interface = iface.and_then(|i| {
        let last = last_segment(i)?;
        Some((reader.def(file, last.index())?, last.text(text).to_string()))
    });
    // A class is derived by the compiler, never implemented
    // (`types.class.derive.compiler`).
    if let Some(i) = iface
        && let Some((class, _, _)) = interface
            .as_ref()
            .and_then(|(d, _)| std_name(Some(*d)))
            .filter(|(name, _, _)| matches!(*name, "Copy" | "Discard" | "Logical"))
    {
        let help = if class == "Discard" {
            "every type is `Discard` unless it is declared `#[derive(!Discard)]`".to_string()
        } else {
            format!("write `#[derive({class})]` on the type's declaration")
        };
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::CLASS_IMPLEMENTED,
                format!("`{class}` is derived, not implemented"),
                i.span(),
                "a class",
            )
            .help(help)
            .note("the compiler derives `Copy`, `Logical` and `!Discard`, and checks what each requires of the fields"),
        ));
    }
    let id = ImplId(sigs.impls.len() as u32);
    sigs.impls.push(ImplSig {
        file,
        node: n.index(),
        self_ty,
        interface,
        methods: Vec::new(),
    });
    let Some(list) = n.child(K::ItemList) else {
        return;
    };
    for f in list.children().filter(|c| c.kind() == K::FnItem) {
        let fid = function(
            reader,
            sigs,
            aliases,
            file,
            f,
            &generics,
            Some(self_ty),
            Some(id),
        );
        if let Some((Def::Item(iface), _)) = &sigs.impls[id.0 as usize].interface {
            let decl = reader.resolved.world.item(*iface);
            sigs.fns[fid.0 as usize].vis = decl.vis;
            sigs.fns[fid.0 as usize].visibility_file = decl.file;
        }
        sigs.impls[id.0 as usize].methods.push(fid);
    }
}

#[allow(clippy::too_many_arguments)]
fn function(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &FastMap<ItemId, (FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    outer: &[Generic],
    self_ty: Option<Ty>,
    owner: Option<ImplId>,
) -> FnId {
    let text = reader.text(file);
    let generics = read_generics(reader, file, n, outer);
    let name = n.child(K::Ident);
    let logic = n.child(K::Logic).is_some();
    let mut lower = Lower {
        reader,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        self_ty,
        diags: &mut sigs.diags,
        aliases,
        expanding: Vec::new(),
    };
    let mut receiver = None;
    let mut params = Vec::new();
    if let Some(ps) = n.child(K::Params) {
        for p in ps.children() {
            match p.kind() {
                K::SelfParam => {
                    let mode = if p.child(K::Amp).is_some() {
                        if p.child(K::Mut).is_some() {
                            Mode::Mut
                        } else {
                            Mode::Shr
                        }
                    } else {
                        Mode::Val
                    };
                    if let Some(s) = p.child(K::SelfLower) {
                        receiver = Some((mode, s.index()));
                    }
                }
                K::Param => {
                    let (Some(pname), Some(tnode)) = (
                        p.child(K::Ident),
                        p.children().find(|c| is_type_node(c.kind())),
                    ) else {
                        continue;
                    };
                    let (mode, inner) = mode_of(tnode);
                    let ty = match inner {
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    };
                    params.push(ParamSig {
                        name: pname.text(text).to_string(),
                        decl: pname.index(),
                        mode,
                        ty,
                        span: tnode.span(),
                        mutable: p.child(K::Mut).is_some(),
                    });
                }
                _ => {}
            }
        }
    }
    let (ret, ret_mode, ret_span) = match n.child(K::Ret) {
        None => {
            let unit = lower.interner.mk_list(&[]);
            (lower.interner.mk(Kind::Tuple(unit)), Mode::Val, None)
        }
        Some(r) => match r.child(K::NamedRet) {
            Some(named) => {
                // a logical result is a part of the tuple, of no type this
                // stage knows (`fn.result.logical`)
                let mut tys = Vec::new();
                let mut mode = Mode::Val;
                for p in named.children().filter(|c| c.kind() == K::Param) {
                    let Some(tnode) = p.children().find(|c| is_type_node(c.kind())) else {
                        continue;
                    };
                    if logical_type_node(lower.reader, file, tnode) {
                        tys.push(lower.interner.mk(Kind::Unknown));
                        continue;
                    }
                    let (m, inner) = mode_of(tnode);
                    mode = m;
                    tys.push(match inner {
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    });
                }
                let ty = if tys.len() == 1 {
                    tys[0]
                } else {
                    let l = lower.interner.mk_list(&tys);
                    lower.interner.mk(Kind::Tuple(l))
                };
                (ty, mode, Some(named.span()))
            }
            None => match r.children().find(|c| is_type_node(c.kind())) {
                Some(tnode) => {
                    let (mode, inner) = mode_of(tnode);
                    let ty = match inner {
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    };
                    (ty, mode, Some(tnode.span()))
                }
                None => (lower.interner.mk(Kind::Unknown), Mode::Val, None),
            },
        },
    };
    let id = FnId(sigs.fns.len() as u32);
    sigs.fns.push(FnSig {
        name: name.map_or_else(String::new, |n| n.text(text).to_string()),
        file,
        node: n.index(),
        name_span: name.map_or(n.span(), |n| n.span()),
        vis: Vis::of(n, text),
        visibility_file: file,
        generics,
        receiver,
        params,
        ret,
        ret_mode,
        ret_span,
        logic,
        owner,
    });
    id
}
