//! The signatures of the program's declarations, as types.
//!
//! Built once, before any body is checked, from the syntax trees and what
//! name resolution found; then only read.

use crate::codes;
use crate::replay::{Reuse, Revisions, SourceCache};
use crate::ty::{FastMap, IntTy, Interner, Kind, Std, Store, Ty};
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, FileId, ItemId, ItemKind, LocalKind, Resolved, Vis};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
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

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum GenericKind {
    Type,
    /// a logical parameter: `k: Lifetime`, `a: AllocId`
    Logical,
    Const,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Generic {
    /// the token that declares it
    pub decl: u32,
    pub name: String,
    pub kind: GenericKind,
    /// The declaration of an opaque logical index type, through aliases.
    pub opaque_index: Option<ItemId>,
    /// `T: ?Discard`
    pub maybe_linear: bool,
    /// `T: Copy`
    pub copy: bool,
    pub bound_nodes: Vec<u32>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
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

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct VariantSig {
    pub name: String,
    pub payload: Vec<Ty>,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum AdtKind {
    Struct,
    Enum,
    Union,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AdtSig {
    pub foreign: bool,
    pub item: ItemId,
    pub kind: AdtKind,
    pub name: String,
    pub file: FileId,
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    pub fields: Vec<FieldSig>,
    pub variants: Vec<VariantSig>,
    /// declared `: Copy`, `: !Discard`, `: Logical`
    pub copy: bool,
    pub not_discard: bool,
    pub logical: bool,
    /// where the class is written, or the name if it is not
    pub class_span: Span,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ParamSig {
    pub name: String,
    pub decl: u32,
    pub mode: Mode,
    pub ty: Ty,
    /// Source type node for a by-value proof parameter.
    pub proof_type: Option<u32>,
    /// where the parameter's type is written
    pub span: Span,
    /// declared `mut`
    pub mutable: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct FnId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct ImplId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitApplication {
    pub interface: ItemId,
    pub receiver: Ty,
    pub arguments: Vec<Ty>,
}
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AssociatedSig {
    pub name: String,
    pub node: u32,
    pub token: u32,
    pub copy: bool,
    pub discard: bool,
    /// The declaration supplies an erased type in its checked logical witness.
    pub logical: bool,
    pub indexed: bool,
    pub bounds: Vec<TraitApplication>,
    pub value: Option<Ty>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TraitSig {
    pub file: FileId,
    pub node: u32,
    pub generics: Vec<Generic>,
    /// Uses the same Self-then-trait parameter scope as member signatures.
    pub bounds: Vec<TraitApplication>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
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
    /// Opaque logical results of sealed, trusted std declarations.
    pub logical_results: Vec<Generic>,
    /// `self`, `&self` or `&mut self`, and the token of `self`
    pub receiver: Option<(Mode, u32)>,
    /// The argument in an explicit `self: T` receiver. The method owner stays `Self`.
    pub written_receiver: Option<Ty>,
    pub params: Vec<ParamSig>,
    /// the result's type, whatever mode it is returned with: an accessor's
    /// body ends in a place of that type
    pub ret: Ty,
    /// `-> &T` and `-> &mut T` make the function an accessor
    pub ret_mode: Mode,
    /// where the result type is written
    pub ret_span: Option<Span>,
    pub logic: bool,
    pub resource_step: bool,
    pub owner: Option<ImplId>,
    pub self_ty: Option<Ty>,
    pub trait_owner: Option<ItemId>,
    pub bounds: Vec<TraitApplication>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ImplSig {
    pub file: FileId,
    pub node: u32,
    pub self_ty: Ty,
    /// the trait implemented, as resolution found it, and how it is
    /// written
    pub interface: Option<(Def, String)>,
    /// Ordinary trait type arguments. Logical positions are omitted; None
    /// explicitly records a head this stage cannot represent yet.
    pub interface_args: Option<Vec<Ty>>,
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
}

impl ImplSig {
    pub(crate) fn application(&self) -> Option<TraitApplication> {
        let (Def::Item(interface), _) = self.interface.as_ref()? else {
            return None;
        };
        Some(TraitApplication {
            interface: *interface,
            receiver: self.self_ty,
            arguments: self.interface_args.clone()?,
        })
    }
}

/// A public declaration and, for concrete trait selection, its implementation.
pub type SelectedMethod = (FnId, Option<ImplId>);

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Sigs {
    #[serde(skip)]
    pub(crate) invalid_associated_traits: std::collections::HashSet<ItemId>,
    #[serde(skip)]
    pub(crate) short_heads: std::sync::Arc<crate::associated::HeadIndex>,
    pub target: proverb_target::Target,
    /// Resolved targets of nongeneric extern aliases, for checking/publication.
    #[serde(skip)]
    pub foreign_aliases: FastMap<ItemId, Ty>,
    pub interner: Interner,
    pub adts: FastMap<ItemId, AdtSig>,
    pub fns: Vec<FnSig>,
    pub traits: FastMap<ItemId, TraitSig>,
    pub fn_of_item: FastMap<ItemId, FnId>,
    #[serde(with = "local_functions")]
    pub local_fns: FastMap<(FileId, u32), FnId>,
    pub impls: Vec<ImplSig>,
    /// Parameter kinds are declaration facts, read once per collection shard.
    #[serde(skip)]
    pub(crate) coherence_parameters: FastMap<ItemId, Vec<GenericKind>>,
    /// constants and statics
    pub values: FastMap<ItemId, Ty>,
    /// the impls whose type is an ADT of the program, by the ADT
    #[serde(skip)]
    pub impls_of: FastMap<ItemId, Vec<ImplId>>,
    /// Named candidates in implementation order. Receiver constraints and
    /// visibility are still checked at the use site.
    #[serde(skip)]
    pub(crate) adt_methods: FastMap<ItemId, FastMap<String, Vec<(ImplId, SelectedMethod)>>>,
    /// Every implementation of a resolved trait, including unsupported heads.
    /// Query construction must not scan unrelated packages or discard candidates.
    #[serde(skip)]
    pub(crate) impls_of_trait: FastMap<ItemId, Vec<ImplId>>,
    #[serde(skip)]
    pub primitive_methods: FastMap<Kind, FastMap<String, Vec<SelectedMethod>>>,
    /// the names of the functions each trait of the program declares
    pub interface_fns: FastMap<ItemId, Vec<String>>,
    /// each type alias, by where it is declared
    #[serde(skip)]
    pub aliases: FastMap<ItemId, (FileId, u32)>,
    /// the errors found in declarations, with their files
    #[serde(skip)]
    pub diags: Vec<(FileId, Diagnostic)>,
}

mod local_functions {
    use super::*;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(
        functions: &FastMap<(FileId, u32), FnId>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(functions.iter())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<FastMap<(FileId, u32), FnId>, D::Error> {
        Vec::<((FileId, u32), FnId)>::deserialize(deserializer)
            .map(|values| values.into_iter().collect())
    }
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
    pub heads: &'a crate::associated::HeadIndex,
    pub reader: &'a Reader<'r>,
    pub interner: &'a mut S,
    pub file: FileId,
    pub generics: &'a [Generic],
    pub scoped_indices: Option<&'a FastMap<u32, (u32, ItemId)>>,
    pub self_ty: Option<Ty>,
    pub trait_context: Option<TraitApplication>,
    pub short_queries: Vec<(FileId, u32)>,
    pub diags: &'a mut Vec<(FileId, Diagnostic)>,
    pub aliases: &'a FastMap<ItemId, (FileId, u32)>,
    /// aliases being expanded, against a cycle
    pub expanding: Vec<ItemId>,
    /// The binders of the trait value types being lowered, outermost first:
    /// the tokens that declare them (gen.any.type).
    pub exist_binders: Vec<Vec<u32>>,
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
            K::NeverType => self.mk(Kind::Never),
            K::PathType => self.path(n),
            K::QualifiedType => self.qualified_type(n),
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
            K::ProofType | K::FnType | K::ClosureType | K::ArrowType => self.unknown(),
            _ => self.unknown(),
        }
    }

    fn qualified_type(&mut self, n: Node<'r>) -> Ty {
        let ts = n
            .children()
            .filter(|c| is_type_node(c.kind()))
            .collect::<Vec<_>>();
        let [receiver, path] = ts.as_slice() else {
            return self.unknown();
        };
        let Some(Def::Item(id)) =
            last_segment(*path).and_then(|t| self.reader.def(self.file, t.index()))
        else {
            return self.unknown();
        };
        let item = self.reader.resolved.world.item(id);
        if item.kind != ItemKind::Interface {
            return self.unknown();
        }
        let Some(name) = n.child(K::Ident) else {
            return self.unknown();
        };
        let decl = self.reader.tree(item.file).node(item.node);
        let member = decl
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|m| m.kind() == K::TypeItem)
            .find(|m| {
                m.child(K::Ident).is_some_and(|t| {
                    t.text(self.reader.text(item.file)) == name.text(self.reader.text(self.file))
                })
            });
        let Some(member) = member else {
            return self.unknown();
        };
        // Indexed associated members are kept outside this ordinary-type
        // representation until their logical identity is retained explicitly.
        if n.child(K::GenericArgs).is_some()
            || n.child(K::ValueArgs).is_some()
            || member.child(K::Generics).is_some()
            || member.child(K::Params).is_some()
        {
            return self.unknown();
        }
        let parameters = generics_of(self.reader, id);
        if parameters.iter().any(|g| g.kind != GenericKind::Type) {
            return self.unknown();
        }
        let receiver = self.ty(*receiver);
        let arguments = self.args(*path);
        if parameters.len() != arguments.len() {
            return self.unknown();
        }
        let all = std::iter::once(receiver)
            .chain(arguments)
            .collect::<Vec<_>>();
        let list = self.interner.mk_list(&all);
        self.mk(Kind::Associated(
            id,
            member.child(K::Ident).unwrap().index(),
            list,
        ))
    }

    pub(crate) fn args(&mut self, path: Node<'r>) -> Vec<Ty> {
        match last_args(path) {
            Some(args) => args
                .children()
                .filter(|c| !c.is_token())
                .map(|c| match c.kind() {
                    K::PathType
                    | K::NeverType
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

    pub(crate) fn index_argument(&mut self, arg: Node<'r>, expected: ItemId) -> Ty {
        if matches!(arg.kind(), K::PathType | K::PathExpr)
            && arg.children().filter(|n| n.kind() == K::PathSeg).count() == 1
            && last_args(arg).is_none()
            && arg.child(K::ValueArgs).is_none()
            && let Some(Def::Local(local)) =
                last_segment(arg).and_then(|name| self.reader.def(self.file, name.index()))
        {
            if let Some(&(scope, opaque)) =
                self.scoped_indices.and_then(|keys| keys.get(&local.decl))
                && opaque == expected
            {
                return self.mk(Kind::ScopedIndex(scope, opaque));
            }
            if let Some((i, _)) = self.generics.iter().enumerate().find(|(_, parameter)| {
                parameter.decl == local.decl && parameter.opaque_index == Some(expected)
            }) {
                return self.mk(Kind::Param(i as u32));
            }
        }
        if let Some(Def::Local(local)) =
            last_segment(arg).and_then(|name| self.reader.def(self.file, name.index()))
            && let Some(parameter) = self.generics.iter().find(|p| p.decl == local.decl)
            && parameter.kind == GenericKind::Logical
            && parameter.opaque_index.is_none()
            && parameter.bound_nodes.iter().any(|&bound| {
                let node = self.reader.tree(self.file).node(bound);
                node.child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|n| self.reader.def(self.file, n.index()))
                    .is_some_and(|d| {
                        matches!(d, Def::Item(id)
                        if self.reader.resolved.world.item(id).kind == ItemKind::Struct
                            && declared_class(self.reader, id).2)
                    })
            })
        {
            // Fully public logical aggregates still lack a runtime index
            // representation. Keep the earlier source fragment pending;
            // an unknown argument cannot construct a checked indexed shape.
            return self.unknown();
        }
        let expected = &self.reader.resolved.world.item(expected).name;
        self.error(Diagnostic::new(
            codes::MISMATCH,
            format!("expected a logical parameter of type `{expected}` as this index"),
            arg.span(),
            "this is not a parameter of the required logical type",
        ))
    }

    fn requirements(&mut self, receiver: Ty, nodes: &[u32]) -> Vec<TraitApplication> {
        let mut out = vec![];
        for &node in nodes {
            let bound = self.reader.tree(self.file).node(node);
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let Some(last) = last_segment(path) else {
                continue;
            };
            let Some(Def::Item(interface)) = self.reader.def(self.file, last.index()) else {
                continue;
            };
            if self.reader.resolved.world.item(interface).kind != ItemKind::Interface {
                continue;
            }
            let arguments = self.args(path);
            out.push(TraitApplication {
                interface,
                receiver,
                arguments,
            });
        }
        out
    }
    fn bounds(&mut self) -> Vec<TraitApplication> {
        let mut out = vec![];
        for (i, p) in self.generics.iter().enumerate() {
            let receiver = self.interner.mk(Kind::Param(i as u32));
            out.extend(self.requirements(receiver, &p.bound_nodes));
        }
        out
    }
    fn associated(
        &mut self,
        decl: Node<'r>,
        application: Option<&TraitApplication>,
    ) -> Vec<AssociatedSig> {
        let mut out = vec![];
        for member in decl
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|m| m.kind() == K::TypeItem)
        {
            let Some(token) = member.child(K::Ident) else {
                continue;
            };
            let mut copy = false;
            let mut discard = true;
            let mut logical = false;
            let nodes = member
                .child(K::Bounds)
                .into_iter()
                .flat_map(|b| b.children())
                .filter(|b| b.kind() == K::Bound)
                .map(|b| b.index())
                .collect::<Vec<_>>();
            for &node in &nodes {
                let bound = self.reader.tree(self.file).node(node);
                let class = bound
                    .child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|t| self.reader.def(self.file, t.index()))
                    .and_then(|d| std_name(Some(d)));
                match class.map(|(name, _, _)| name) {
                    Some("Copy") => copy = true,
                    Some("Discard") if bound.child(K::Question).is_some() => discard = false,
                    Some("Logical") => logical = true,
                    _ => {}
                }
            }
            let value = member
                .children()
                .find(|c| is_type_node(c.kind()))
                .map(|t| self.ty(t));
            let bounds = if let Some(app) = application {
                let parts = std::iter::once(app.receiver)
                    .chain(app.arguments.iter().copied())
                    .collect::<Vec<_>>();
                let args = self.interner.mk_list(&parts);
                let projection = self.mk(Kind::Associated(app.interface, token.index(), args));
                self.requirements(projection, &nodes)
            } else {
                vec![]
            };
            out.push(AssociatedSig {
                name: token.text(self.reader.text(self.file)).into(),
                node: member.index(),
                token: token.index(),
                copy,
                discard,
                logical,
                indexed: member.child(K::Generics).is_some() || member.child(K::Params).is_some(),
                bounds,
                value,
            });
        }
        out
    }

    fn short_associated(&mut self, path: Node<'r>) -> Ty {
        if self.short_queries.contains(&(self.file, path.index())) {
            return self.unknown();
        }
        if path.child(K::ValueArgs).is_some()
            || path
                .children()
                .filter(|n| n.kind() == K::PathSeg)
                .any(|s| s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
        {
            return self.unknown();
        }
        let names = segments(path);
        let Some(last) = names.last() else {
            return self.unknown();
        };
        let name = last.text(self.reader.text(self.file));
        self.short_queries.push((self.file, path.index()));
        let mut applications = vec![];
        let mut concrete_receiver = false;
        if let Some(app) = &self.trait_context
            && (names.len() == 1
                || (names.len() == 2
                    && self.reader.def(self.file, names[0].index()) == Some(Def::SelfType)))
        {
            applications.push(app.clone());
        }
        if names.len() == 2
            && let Some(Def::Local(local)) = self.reader.def(self.file, names[0].index())
            && let Some(i) = self.generics.iter().position(|g| g.decl == local.decl)
        {
            let receiver = self.mk(Kind::Param(i as u32));
            let nodes = self.generics[i].bound_nodes.clone();
            // Bound arguments are read in the same declaration scope.
            // Recursive short-path queries do not invent an identity.
            for node in nodes {
                let bound = self.reader.tree(self.file).node(node);
                let Some(written) = bound.child(K::PathType) else {
                    continue;
                };
                let Some(tok) = last_segment(written) else {
                    continue;
                };
                let Some(Def::Item(_)) = self.reader.def(self.file, tok.index()) else {
                    continue;
                };
                applications.extend(self.requirements(receiver, &[node]));
            }
        }
        if names.len() == 2
            && let Some(def) = self.reader.def(self.file, names[0].index())
            && let Some(root) = crate::associated::root(self.reader, def).or_else(|| {
                if def != Def::SelfType || self.trait_context.is_some() {
                    return None;
                }
                let kind = self.interner.kind(self.self_ty?);
                let name = match kind {
                    Kind::Adt(id, args) if self.interner.len(args) == 0 => {
                        return Some(crate::associated::Root::Data(id));
                    }
                    Kind::Int(i) => i.name(),
                    Kind::Bool => "bool",
                    Kind::Char => "char",
                    Kind::Str => "str",
                    Kind::Float(32) => "f32",
                    Kind::Float(64) => "f64",
                    _ => return None,
                };
                BUILTIN
                    .iter()
                    .position(|(n, m, _)| *n == name && *m == "prim")
                    .map(|i| crate::associated::Root::Primitive(i as u16))
            })
        {
            concrete_receiver = true;
            let receiver = match root {
                crate::associated::Root::Data(id) => {
                    if !generics_of(self.reader, id).is_empty() {
                        self.short_queries.pop();
                        return self.unknown();
                    }
                    let args = self.interner.mk_list(&[]);
                    self.mk(Kind::Adt(id, args))
                }
                crate::associated::Root::Primitive(i) => {
                    let k = match BUILTIN[i as usize].0 {
                        "bool" => Kind::Bool,
                        "char" => Kind::Char,
                        "str" => Kind::Str,
                        "f32" => Kind::Float(32),
                        "f64" => Kind::Float(64),
                        name => IntTy::from_name(name).map_or(Kind::Unknown, Kind::Int),
                    };
                    self.mk(k)
                }
            };
            let Some(interfaces) = self.heads.candidates(self.reader, self.file, root, name) else {
                self.short_queries.pop();
                return self.unknown();
            };
            applications.extend(interfaces.into_iter().map(|interface| TraitApplication {
                interface,
                receiver,
                arguments: vec![],
            }));
        }
        let mut candidates = vec![];
        for app in applications {
            let item = self.reader.resolved.world.item(app.interface);
            let declaration = self.reader.tree(item.file).node(item.node);
            let member = declaration
                .child(K::ItemList)
                .into_iter()
                .flat_map(|l| l.children())
                .filter(|m| m.kind() == K::TypeItem)
                .find(|m| {
                    m.child(K::Ident)
                        .is_some_and(|t| t.text(self.reader.text(item.file)) == name)
                });
            let Some(member) = member else { continue };
            if member.child(K::Generics).is_some() || member.child(K::Params).is_some() {
                self.short_queries.pop();
                return self.unknown();
            }
            let parts = std::iter::once(app.receiver)
                .chain(app.arguments)
                .collect::<Vec<_>>();
            let args = self.interner.mk_list(&parts);
            let projection = self.mk(Kind::Associated(
                app.interface,
                member.child(K::Ident).unwrap().index(),
                args,
            ));
            if !candidates.contains(&projection) {
                candidates.push(projection);
            }
        }
        self.short_queries.pop();
        if candidates.len() == 1 {
            candidates[0]
        } else {
            let missing = candidates.is_empty();
            self.error(Diagnostic::new(if missing { codes::NO_MEMBER } else { codes::METHOD_CLASH },
                if missing { format!("no declared trait application supplies the associated type `{name}`") }
                else { format!("more than one declared trait application supplies the associated type `{name}`") },
                last.span(),if missing { "associated type is unavailable" } else { "ambiguous associated type" })
                .help(if missing && concrete_receiver { "ensure a visible trait supplies this associated type for the receiver" }
                    else if missing { "declare the trait bound that supplies this associated type" }
                    else { "write a qualified type naming the receiver and complete trait application" }))
        }
    }

    fn path(&mut self, n: Node<'r>) -> Ty {
        // Logical indices must not collapse to an index-free source identity.
        if n.child(K::ValueArgs).is_some() {
            return self.unknown();
        }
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
            Some(Def::Builtin(i)) if BUILTIN[i as usize].0 == "Any" => self.exist_type(n, last),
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
                        let parameters = generics_of(self.reader, id);
                        let args = if parameters.iter().any(|p| p.opaque_index.is_some()) {
                            last_args(n)
                                .into_iter()
                                .flat_map(|l| l.children())
                                .filter(|c| !c.is_token())
                                .enumerate()
                                .map(|(i, arg)| {
                                    if let Some(expected) =
                                        parameters.get(i).and_then(|p| p.opaque_index)
                                    {
                                        self.index_argument(arg, expected)
                                    } else {
                                        self.ty(arg)
                                    }
                                })
                                .collect()
                        } else {
                            self.args(n)
                        };
                        let wanted = parameters.len();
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
            Some(Def::Local(local))
                if local.kind == LocalKind::Generic
                    && let Some((level, index)) = self
                        .exist_binders
                        .iter()
                        .enumerate()
                        .rev()
                        .find_map(|(level, frame)| {
                            frame
                                .iter()
                                .position(|d| *d == local.decl)
                                .map(|index| (level, index))
                        }) =>
            {
                if last_args(n).is_some() {
                    self.args(n);
                }
                // a de Bruijn index: 0 is the innermost trait value type
                let depth = self.exist_binders.len() - 1 - level;
                self.mk(Kind::Bound(depth as u32, index as u32))
            }
            Some(Def::Local(local)) if local.kind == LocalKind::Generic => {
                match self.generics.iter().position(|g| g.decl == local.decl) {
                    Some(i) if self.generics[i].kind == GenericKind::Type => {
                        self.mk(Kind::Param(i as u32))
                    }
                    _ => self.unknown(),
                }
            }
            Some(Def::Local(local)) if local.kind == LocalKind::Associated => {
                self.short_associated(n)
            }
            Some(Def::Member) => self.short_associated(n),
            Some(Def::SelfType) => self.self_ty.unwrap_or_else(|| self.unknown()),
            Some(Def::Unresolved) => self.mk(Kind::Error),
            _ => {
                let _ = text;
                self.unknown()
            }
        }
    }

    /// A path in a value or pattern position read as a type.
    pub(crate) fn path_type(&mut self, n: Node<'r>) -> Ty {
        self.path(n)
    }

    /// `Any<|S: B, ..| Body>` (gen.any.type).
    fn exist_type(&mut self, n: Node<'r>, last: Node<'r>) -> Ty {
        let args: Vec<Node<'r>> = last_args(n)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|c| !c.is_token())
            .collect();
        let [exist] = args.as_slice() else {
            return self.error(Diagnostic::new(
                codes::WRONG_COUNT,
                "`Any` takes one argument, its binders and body: `Any<|S: Bound| Body>`",
                last_args(n).map_or(last.span(), |a| a.span()),
                "not one binder list and body",
            ));
        };
        if exist.kind() != K::ExistType {
            self.ty(*exist);
            return self.error(Diagnostic::new(
                codes::MISMATCH,
                "the argument of `Any` is a binder list and a body: `Any<|S: Bound| Body>`",
                exist.span(),
                "no binder list",
            ));
        }
        let binders: Vec<Node<'r>> = exist
            .children()
            .filter(|c| c.kind() == K::ExistBinder)
            .collect();
        let decls: Vec<u32> = binders
            .iter()
            .filter_map(|b| b.child(K::Ident).map(|t| t.index()))
            .collect();
        self.exist_binders.push(decls);
        let mut specs = Vec::new();
        for (index, b) in binders.iter().enumerate() {
            let receiver = self.mk(Kind::Bound(0, index as u32));
            let mut discard = true;
            let mut bounds = Vec::new();
            for bound in b
                .child(K::Bounds)
                .into_iter()
                .flat_map(|bs| bs.children())
                .filter(|c| c.kind() == K::Bound)
            {
                let Some(path) = bound.child(K::PathType) else {
                    continue;
                };
                let def = last_segment(path).and_then(|t| self.reader.def(self.file, t.index()));
                if bound.child(K::Question).is_some() {
                    if matches!(def, Some(Def::Builtin(i)) if BUILTIN[i as usize].0 == "Discard") {
                        discard = false;
                    }
                    continue;
                }
                match def {
                    Some(Def::Item(interface))
                        if self.reader.resolved.world.item(interface).kind
                            == ItemKind::Interface =>
                    {
                        let mut parts = vec![receiver];
                        parts.extend(self.args(path));
                        let l = self.interner.mk_list(&parts);
                        bounds.push(self.mk(Kind::BoundSpec(interface, l)));
                    }
                    // classes written as bounds: `Discard`, `Copy`
                    Some(Def::Builtin(_)) => {}
                    _ => {
                        self.ty(path);
                    }
                }
            }
            // gen.any.type: equal when the bounds are equal in any order
            bounds.sort();
            bounds.dedup();
            let l = self.interner.mk_list(&bounds);
            specs.push(self.mk(Kind::ExistBinder(l, discard)));
        }
        let body = exist
            .children()
            .filter(|c| !c.is_token() && c.kind() != K::ExistBinder)
            .last()
            .map(|b| self.ty(b));
        self.exist_binders.pop();
        let Some(body) = body else {
            return self.unknown();
        };
        for (index, b) in binders.iter().enumerate() {
            if !mentions_bound(self.interner, body, 0, index as u32) {
                let name = b.child(K::Ident).map_or(b.span(), |t| t.span());
                return self.error(Diagnostic::new(
                    codes::MISMATCH,
                    "a binder of a trait value type must occur in its body (gen.any.type)",
                    name,
                    "not in the body",
                ));
            }
        }
        for (index, b) in binders.iter().enumerate() {
            let index = index as u32;
            let target = |k: Kind, depth: u32| matches!(k, Kind::Bound(d, i) if d == depth && i == index);
            if layout_depends(self.reader, &*self.interner, body, 0, &target) {
                let name = b.child(K::Ident).map_or(b.span(), |t| t.span());
                let text = self.reader.text(self.file);
                let shown = b.child(K::Ident).map_or("it", |t| t.text(text));
                return self.error(
                    Diagnostic::new(
                        codes::BODY_NOT_LAYOUT_INDEPENDENT,
                        "the layout of a trait value's body must not depend on its hidden types (gen.any.layout)",
                        name,
                        format!("`{shown}` occurs where the body's layout depends on it"),
                    )
                    .help(format!(
                        "put `{shown}` behind a pointer, or in a parameter its type declares with `#[derive(LayoutIndependent(..))]`"
                    )),
                );
            }
        }
        let l = self.interner.mk_list(&specs);
        self.mk(Kind::Exist(body, l))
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
            heads: self.heads,
            reader: self.reader,
            interner: &mut *self.interner,
            file,
            generics: &generics,
            scoped_indices: None,
            self_ty: None,
            diags: &mut *self.diags,
            aliases: self.aliases,
            expanding: std::mem::take(&mut self.expanding),
            trait_context: None,
            short_queries: vec![],
            exist_binders: Vec::new(),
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
                if it.kind == ItemKind::Interface {
                    return false;
                }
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

fn opaque_index_type(reader: &Reader<'_>, mut def: Def) -> Option<ItemId> {
    let mut seen = Vec::new();
    while let Def::Item(id) = def {
        if seen.contains(&id) {
            return None;
        }
        seen.push(id);
        let item = reader.resolved.world.item(id);
        let decl = reader.tree(item.file).node(item.node);
        if decl.child(K::Generics).is_some() {
            return None;
        }
        if item.kind == ItemKind::Type {
            let name = last_segment(decl.child(K::PathType)?)?;
            def = reader.def(item.file, name.index())?;
        } else {
            let private_field = decl
                .child(K::FieldList)
                .into_iter()
                .flat_map(|fs| fs.children())
                .any(|field| field.kind() == K::Field && field.child(K::Vis).is_none());
            return (item.kind == ItemKind::Struct
                && private_field
                && declared_class(reader, id).2)
                .then_some(id);
        }
    }
    None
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
            opaque_index: None,
            maybe_linear: false,
            copy: false,
            bound_nodes: p
                .child(K::Bounds)
                .into_iter()
                .flat_map(|b| b.children())
                .filter(|b| b.kind() == K::Bound)
                .map(|b| b.index())
                .collect(),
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
                    Some(d) if logical_bound(reader, d) => {
                        generic.kind = GenericKind::Logical;
                        if !question
                            && generic.bound_nodes.len() == 1
                            && last_args(path).is_none()
                            && path.child(K::ValueArgs).is_none()
                        {
                            generic.opaque_index = opaque_index_type(reader, d);
                        }
                    }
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

pub(crate) fn is_type_node(k: K) -> bool {
    k.is_type_node()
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
    collect_with_cache(resolved, threads, None).0
}

pub(crate) fn collect_with_cache(
    resolved: &Resolved,
    threads: usize,
    cache: Option<(&dyn SourceCache, &Revisions)>,
) -> (Sigs, Reuse) {
    let world = &resolved.world;
    let heads = std::sync::Arc::new(crate::associated::HeadIndex::new(&Reader { resolved }));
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
    let per = if cache.is_some() {
        1
    } else {
        world.files.len().div_ceil(runs).max(1)
    };
    let parts = proverb_resolve::in_parallel(world.files.len().div_ceil(per), threads, |r| {
        let start = r * per;
        let end = (start + per).min(world.files.len());
        let mut sigs = Sigs {
            short_heads: heads.clone(),
            ..Default::default()
        };
        let cached = cache.map(|(cache, revisions)| (cache, revisions.signature_shard(start, end)));
        if let Some((cache, key)) = cached
            && let Some(bytes) = cache.read("module-signatures", r, 0, key)
            && let Ok(mut previous) = postcard::from_bytes::<Sigs>(&bytes)
            && previous.interner.standalone()
        {
            for index in start..end {
                check_class_arguments(&mut previous, &Reader { resolved }, FileId(index as u32));
            }
            return (previous, true);
        }
        for (i, items) in items_of.iter().enumerate().skip(start).take(per) {
            collect_file(&mut sigs, resolved, &aliases, items, FileId(i as u32));
        }
        if let Some((cache, key)) = cached
            && sigs.diags.is_empty()
            && let Ok(bytes) = postcard::to_allocvec(&sigs)
        {
            cache.write("module-signatures", r, 0, key, bytes);
        }
        for index in start..end {
            check_class_arguments(&mut sigs, &Reader { resolved }, FileId(index as u32));
        }
        (sigs, false)
    });
    let mut reuse = Reuse::default();
    let mut sigs = merge(
        parts.into_iter().map(|(sigs, hit)| {
            reuse.record(hit);
            sigs
        }),
        aliases,
    );
    sigs.short_heads = heads;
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
            heads: &sigs.short_heads,
            reader: &reader,
            interner: &mut sigs.interner,
            file,
            generics: &[],
            scoped_indices: None,
            self_ty: None,
            diags: &mut sigs.diags,
            aliases: &sigs.aliases,
            expanding: Vec::new(),
            exist_binders: Vec::new(),
            trait_context: None,
            short_queries: vec![],
        };
        let target = lower.ty(target);
        sigs.foreign_aliases.insert(id, target);
    }
    (sigs, reuse)
}

fn check_class_arguments(sigs: &mut Sigs, reader: &Reader<'_>, file_id: FileId) {
    // Classes have no arguments. Do this once per written bound, before any
    // source bound becomes a Copy/Discard flag shared by member signatures.
    for bound in reader.tree(file_id).all().filter(|n| n.kind() == K::Bound) {
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        let class = last_segment(path)
            .and_then(|t| reader.def(file_id, t.index()))
            .and_then(|d| std_name(Some(d)));
        if !matches!(class, Some(("Copy" | "Discard", _, _))) {
            continue;
        }
        for args in path
            .children()
            .filter(|s| s.kind() == K::PathSeg)
            .flat_map(|s| s.children())
            .chain(path.child(K::ValueArgs))
            .filter(|a| {
                matches!(a.kind(), K::GenericArgs | K::ValueArgs)
                    && a.children().any(|c| !c.is_token())
            })
        {
            let name = class.unwrap().0;
            sigs.diags.push((
                file_id,
                Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("`{name}` takes no type or logical arguments"),
                    args.span(),
                    "arguments supplied to a compiler-known class",
                )
                .help(format!("write `{name}` without arguments")),
            ));
        }
    }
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
            heads: &sigs.short_heads,
            reader: &reader,
            interner: &mut sigs.interner,
            file,
            generics: &generics,
            scoped_indices: None,
            self_ty: Some(self_ty),
            diags: &mut sigs.diags,
            aliases,
            expanding: Vec::new(),
            exist_binders: Vec::new(),
            trait_context: None,
            short_queries: vec![],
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
                            vis: reader.resolved.world.visibility_of(file, f).min(item.vis),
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
        let bounds = lower.bounds();
        sigs.adts.insert(
            id,
            AdtSig {
                foreign: decl.child(K::Extern).is_some(),
                item: id,
                kind,
                name: item.name.clone(),
                file,
                generics,
                bounds,
                fields,
                variants,
                copy,
                not_discard,
                logical,
                class_span: class_span.unwrap_or(item.name_span),
            },
        );
        // gen.any.layout.marker: the declaration holds of the runtime fields
        let adt = &sigs.adts[&id];
        let runtime: Vec<Ty> = adt
            .fields
            .iter()
            .filter(|f| !f.logical && !f.proof)
            .map(|f| f.ty)
            .chain(adt.variants.iter().flat_map(|v| v.payload.iter().copied()))
            .collect();
        for (position, at) in layout_independent_params(&reader, id) {
            let target = |k: Kind, _| k == Kind::Param(position);
            if runtime
                .iter()
                .any(|t| layout_depends(&reader, &sigs.interner, *t, 0, &target))
            {
                let name = &sigs.adts[&id].generics[position as usize].name;
                sigs.diags.push((
                    file,
                    Diagnostic::new(
                        codes::BODY_NOT_LAYOUT_INDEPENDENT,
                        format!("the layout of `{}` depends on `{name}` (gen.any.layout.marker)", item.name),
                        at,
                        format!("a runtime field holds `{name}` other than behind a pointer"),
                    )
                    .help("only a parameter that occurs behind a pointer, or only in proofs and logical fields, may be declared"),
                ));
            }
        }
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

    for &id in items {
        let item = world.item(id);
        if item.kind != ItemKind::Interface {
            continue;
        }
        let decl = reader.tree(item.file).node(item.node);
        let generics = read_generics(&reader, item.file, decl, &[]);
        let mut outer = vec![Generic {
            decl: u32::MAX,
            name: "Self".into(),
            kind: GenericKind::Type,
            opaque_index: None,
            maybe_linear: true,
            copy: false,
            bound_nodes: vec![],
        }];
        outer.extend(generics.clone());
        let self_ty = sigs.interner.mk(Kind::Param(0));
        let arguments = (0..generics.len())
            .map(|i| sigs.interner.mk(Kind::Param(i as u32 + 1)))
            .collect::<Vec<_>>();
        let mut methods = vec![];
        for member in decl
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|n| n.kind() == K::FnItem)
        {
            let fid = function(
                &reader,
                sigs,
                aliases,
                item.file,
                member,
                &outer,
                Some(self_ty),
                None,
                Some(TraitApplication {
                    interface: id,
                    receiver: self_ty,
                    arguments: arguments.clone(),
                }),
            );
            let f = &mut sigs.fns[fid.0 as usize];
            f.trait_owner = Some(id);
            f.vis = item.vis;
            f.visibility_file = item.file;
            f.bounds.insert(
                0,
                TraitApplication {
                    interface: id,
                    receiver: self_ty,
                    arguments: arguments.clone(),
                },
            );
            methods.push(fid);
        }
        let mut lower = Lower {
            heads: &sigs.short_heads,
            reader: &reader,
            interner: &mut sigs.interner,
            file: item.file,
            generics: &outer,
            scoped_indices: None,
            self_ty: Some(self_ty),
            diags: &mut sigs.diags,
            aliases,
            expanding: vec![],
            exist_binders: Vec::new(),
            trait_context: None,
            short_queries: vec![],
        };
        let app = TraitApplication {
            interface: id,
            receiver: self_ty,
            arguments,
        };
        lower.trait_context = Some(app.clone());
        let mut bounds = lower.bounds();
        let inherited = decl
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
            .map(|b| b.index())
            .collect::<Vec<_>>();
        bounds.extend(lower.requirements(self_ty, &inherited));
        let associated = lower.associated(decl, Some(&app));
        sigs.traits.insert(
            id,
            TraitSig {
                file: item.file,
                node: item.node,
                generics,
                bounds,
                methods,
                associated,
            },
        );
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
            heads: &sigs.short_heads,
            reader: &reader,
            interner: &mut sigs.interner,
            file: item.file,
            generics: &[],
            scoped_indices: None,
            self_ty: None,
            diags: &mut sigs.diags,
            aliases,
            expanding: Vec::new(),
            exist_binders: Vec::new(),
            trait_context: None,
            short_queries: vec![],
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
            let f = function(&reader, sigs, aliases, file_id, decl, &[], None, None, None);
            if let Some(item) = item_at(decl.index()) {
                sigs.fn_of_item.insert(item, f);
            }
        }
    }
    // Resolution already visits block-local declarations. Reuse its index
    // instead of walking every expression in every body a second time.
    for &node in &resolved.files[file_id.0 as usize].local_functions {
        let decl = reader.tree(file_id).node(node);
        let f = function(&reader, sigs, aliases, file_id, decl, &[], None, None, None);
        if let Some(name) = decl.child(K::Ident) {
            sigs.local_fns.insert((file_id, name.index()), f);
        }
    }
}

/// The signatures of the files, in their order, as one: each file's types
/// moved into one interner, and its functions and `impl` blocks numbered
/// after those of the files before it.
fn merge(parts: impl IntoIterator<Item = Sigs>, aliases: FastMap<ItemId, (FileId, u32)>) -> Sigs {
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
            for b in &mut adt.bounds {
                b.receiver = mv(b.receiver);
                for t in &mut b.arguments {
                    *t = mv(*t);
                }
            }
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
            f.self_ty = f.self_ty.map(&mut mv);
            f.written_receiver = f.written_receiver.map(&mut mv);
            for b in &mut f.bounds {
                b.receiver = mv(b.receiver);
                for t in &mut b.arguments {
                    *t = mv(*t);
                }
            }
            f.owner = f.owner.map(|o| ImplId(o.0 + impl_base));
            out.fns.push(f);
        }
        for mut imp in part.impls {
            imp.self_ty = mv(imp.self_ty);
            if let Some(args) = &mut imp.interface_args {
                for arg in args {
                    *arg = mv(*arg);
                }
            }
            for b in &mut imp.bounds {
                b.receiver = mv(b.receiver);
                for t in &mut b.arguments {
                    *t = mv(*t);
                }
            }
            for a in &mut imp.associated {
                a.value = a.value.map(&mut mv);
                for b in &mut a.bounds {
                    b.receiver = mv(b.receiver);
                    for argument in &mut b.arguments {
                        *argument = mv(*argument);
                    }
                }
            }
            for m in &mut imp.methods {
                m.0 += fn_base;
            }
            out.impls.push(imp);
        }
        for (id, mut t) in part.traits {
            for b in &mut t.bounds {
                b.receiver = mv(b.receiver);
                for t in &mut b.arguments {
                    *t = mv(*t);
                }
            }
            for a in &mut t.associated {
                a.value = a.value.map(&mut mv);
                for b in &mut a.bounds {
                    b.receiver = mv(b.receiver);
                    for argument in &mut b.arguments {
                        *argument = mv(*argument);
                    }
                }
            }
            for m in &mut t.methods {
                m.0 += fn_base;
            }
            out.traits.insert(id, t);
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
        if let Some((Def::Item(trait_id), _)) = imp.interface.as_ref() {
            out.impls_of_trait
                .entry(*trait_id)
                .or_default()
                .push(ImplId(i as u32));
        }
        if let Kind::Adt(adt, _) = out.interner.global_kind(imp.self_ty) {
            out.impls_of.entry(adt).or_default().push(ImplId(i as u32));
        }
    }
    for (i, imp) in out.impls.iter().enumerate() {
        let head = out.interner.global_kind(imp.self_ty);
        let primitive = matches!(
            head,
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_) | Kind::Str | Kind::Never
        ) || matches!(head,Kind::Tuple(l) if out.interner.global_list(l).is_empty());
        if primitive || matches!(head, Kind::Adt(..)) {
            let implementation = ImplId(i as u32);
            let declaration = imp.interface.as_ref().and_then(|(def, _)| match def {
                Def::Item(id) if imp.interface_args.is_some() => out.traits.get(id),
                _ => None,
            });
            let (methods, owner) = declaration.map_or((&imp.methods, None), |tr| {
                (&tr.methods, Some(implementation))
            });
            for &f in methods {
                let name = out.fns[f.0 as usize].name.clone();
                if let Kind::Adt(adt, _) = head {
                    out.adt_methods
                        .entry(adt)
                        .or_default()
                        .entry(name)
                        .or_default()
                        .push((implementation, (f, owner)));
                } else {
                    out.primitive_methods
                        .entry(head)
                        .or_default()
                        .entry(name)
                        .or_default()
                        .push((f, owner));
                }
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
    let paths: Vec<Node<'_>> = n.children().filter(|c| is_type_node(c.kind())).collect();
    let implements = n.child(K::For).is_some();
    let (iface, ty_node) = match (implements, paths.as_slice()) {
        (true, [i, t, ..]) => (Some(*i), Some(*t)),
        (false, [t, ..]) => (None, Some(*t)),
        _ => (None, None),
    };
    let mut lower = Lower {
        heads: &sigs.short_heads,
        reader,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        self_ty: None,
        diags: &mut sigs.diags,
        aliases,
        expanding: Vec::new(),
        exist_binders: Vec::new(),
        trait_context: None,
        short_queries: vec![],
    };
    let self_ty = match ty_node {
        Some(t) => lower.ty(t),
        None => lower.interner.mk(Kind::Unknown),
    };
    let interface = iface.and_then(|i| {
        let last = last_segment(i)?;
        Some((reader.def(file, last.index())?, last.text(text).to_string()))
    });
    let interface_args: Option<Vec<Ty>> = match (iface, interface.as_ref()) {
        (Some(path), Some((Def::Item(id), _))) => {
            let parameters = sigs.coherence_parameters.entry(*id).or_insert_with(|| {
                generics_of(reader, *id)
                    .into_iter()
                    .map(|p| p.kind)
                    .collect()
            });
            let args = lower.args(path);
            if args.len() != parameters.len() || parameters.contains(&GenericKind::Const) {
                None
            } else {
                Some(
                    parameters
                        .iter()
                        .zip(args)
                        .filter_map(|(p, t)| (*p != GenericKind::Logical).then_some(t))
                        .collect(),
                )
            }
        }
        _ => None,
    };
    lower.self_ty = Some(self_ty);
    lower.trait_context = match (&interface, &interface_args) {
        (Some((Def::Item(id), _)), Some(args)) => Some(TraitApplication {
            interface: *id,
            receiver: self_ty,
            arguments: args.clone(),
        }),
        _ => None,
    };
    let bounds = lower.bounds();
    let associated = lower.associated(n, None);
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
    // gen.any.no-impl: a trait value type is reached only by destructuring
    if std::iter::once(self_ty)
        .chain(interface_args.iter().flatten().copied())
        .any(|t| mentions_exist(&sigs.interner, t))
    {
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::IMPL_FOR_TRAIT_VALUE,
                "an implementation may not name a trait value type",
                ty_node.map_or(n.span(), |t| t.span()),
                "a trait value type",
            )
            .help("implement the trait for the types the trait value hides; their implementations are reached by destructuring it"),
        ));
    }
    let id = ImplId(sigs.impls.len() as u32);
    sigs.impls.push(ImplSig {
        file,
        node: n.index(),
        self_ty,
        interface,
        interface_args,
        generics: generics.clone(),
        bounds,
        methods: Vec::new(),
        associated,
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
            sigs.impls[id.0 as usize].application(),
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
    trait_context: Option<TraitApplication>,
) -> FnId {
    let text = reader.text(file);
    let generics = read_generics(reader, file, n, outer);
    let mut logical_results = Vec::new();
    if reader
        .resolved
        .world
        .in_std(reader.resolved.world.file(file).module)
        && n.child(K::TrustedNote).is_some()
        && let Some(named) = n.child(K::Ret).and_then(|ret| ret.child(K::NamedRet))
    {
        for parameter in named.children().filter(|c| c.kind() == K::Param) {
            if let Some(name) = parameter.child(K::Ident)
                && let Some(ty) = parameter.child(K::PathType)
                && let Some(def) =
                    last_segment(ty).and_then(|token| reader.def(file, token.index()))
                && let Some(opaque) = opaque_index_type(reader, def)
            {
                logical_results.push(Generic {
                    decl: name.index(),
                    name: name.text(text).to_owned(),
                    kind: GenericKind::Logical,
                    opaque_index: Some(opaque),
                    maybe_linear: false,
                    copy: true,
                    bound_nodes: Vec::new(),
                });
            }
        }
    }
    let extended;
    let binders = if logical_results.is_empty() {
        &generics
    } else {
        extended = [generics.as_slice(), &logical_results].concat();
        &extended
    };
    let name = n.child(K::Ident);
    let logic = n.child(K::Logic).is_some();
    let resource_step = logic
        && [K::Needs, K::Gives]
            .into_iter()
            .filter_map(|clause| n.child(clause))
            .flat_map(|clause| {
                clause
                    .children()
                    .filter(|entry| entry.kind() == K::ContractItem)
            })
            .filter_map(|item| {
                item.child(K::PathType)
                    .or_else(|| item.child(K::RefType)?.child(K::PathType))
            })
            .filter_map(last_segment)
            .any(|token| {
                matches!(reader.def(file, token.index()), Some(Def::Item(id))
                if reader.resolved.world.item(id).kind == ItemKind::Perm)
            });
    let mut lower = Lower {
        heads: &sigs.short_heads,
        reader,
        interner: &mut sigs.interner,
        file,
        generics: binders,
        scoped_indices: None,
        self_ty,
        diags: &mut sigs.diags,
        aliases,
        expanding: Vec::new(),
        exist_binders: Vec::new(),
        trait_context,
        short_queries: vec![],
    };
    let mut receiver = None;
    let mut written_receiver = None;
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
                        written_receiver = p
                            .children()
                            .find(|n| is_type_node(n.kind()))
                            .map(|n| lower.ty(n));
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
                        proof_type: (tnode.kind() == K::ProofType).then_some(tnode.index()),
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
                    if p.child(K::Ident)
                        .is_some_and(|name| logical_results.iter().any(|r| r.decl == name.index()))
                    {
                        continue;
                    }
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
    let bounds = lower.bounds();
    let id = FnId(sigs.fns.len() as u32);
    sigs.fns.push(FnSig {
        name: name.map_or_else(String::new, |n| n.text(text).to_string()),
        file,
        node: n.index(),
        name_span: name.map_or(n.span(), |n| n.span()),
        vis: reader.resolved.world.visibility_of(file, n),
        visibility_file: file,
        generics,
        logical_results,
        receiver,
        written_receiver,
        params,
        ret,
        ret_mode,
        ret_span,
        logic,
        resource_step,
        owner,
        self_ty,
        trait_owner: None,
        bounds,
    });
    id
}

/// Whether the binder `index` of the trait value type `depth` levels out
/// occurs in a type outside a projection.
/// Whether a type mentions a trait value type.
pub(crate) fn mentions_exist(store: &impl Store, t: Ty) -> bool {
    match store.kind(t) {
        Kind::Exist(..) => true,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l) => {
            (0..store.len(l)).any(|k| mentions_exist(store, store.at(l, k)))
        }
        Kind::Array(e, _) | Kind::Slice(e) => mentions_exist(store, e),
        _ => false,
    }
}

pub(crate) fn mentions_bound(store: &impl Store, t: Ty, depth: u32, index: u32) -> bool {
    match store.kind(t) {
        Kind::Bound(d, i) => d == depth && i == index,
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l) => {
            (0..store.len(l)).any(|k| mentions_bound(store, store.at(l, k), depth, index))
        }
        Kind::Array(e, _) | Kind::Slice(e) => mentions_bound(store, e, depth, index),
        Kind::Exist(body, _) => mentions_bound(store, body, depth + 1, index),
        _ => false,
    }
}

/// The positions of the type parameters a struct or enum declares
/// `LayoutIndependent` in (gen.any.layout.marker), from its
/// `#[derive(LayoutIndependent(P, ..))]`. Read from the declaration, so it
/// does not depend on the order signatures are collected in.
pub(crate) fn layout_independent_params(reader: &Reader<'_>, id: ItemId) -> Vec<(u32, Span)> {
    let item = reader.resolved.world.item(id);
    let tree = reader.tree(item.file);
    let decl = tree.node(item.node);
    let text = reader.text(item.file);
    let within = |n: Node<'_>| (n.index()..n.end_index()).map(|i| tree.node(i));
    let generics: Vec<String> = decl
        .child(K::Generics)
        .into_iter()
        .flat_map(|g| g.children())
        .filter(|g| !g.is_token())
        .filter_map(|g| g.child(K::Ident).map(|t| t.text(text).to_string()))
        .collect();
    let mut out = Vec::new();
    for bound in decl
        .child(K::Bounds)
        .into_iter()
        .flat_map(|b| b.children())
        .filter(|b| b.kind() == K::Bound)
    {
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        let named = last_segment(path)
            .and_then(|t| reader.def(item.file, t.index()))
            .is_some_and(|d| matches!(d, Def::Builtin(i) if BUILTIN[i as usize].0 == "LayoutIndependent"));
        if !named {
            continue;
        }
        for args in within(path).filter(|a| a.kind() == K::ValueArgs) {
            for token in within(args).filter(|t| t.kind() == K::Ident) {
                let name = token.text(text);
                if let Some(position) = generics.iter().position(|g| g == name) {
                    out.push((position as u32, token.span()));
                }
            }
        }
    }
    out
}

/// Whether the runtime layout of `t` depends on a type that `target`
/// accepts (gen.any.layout): `target` occurs other than as an argument in a
/// position its type declares `LayoutIndependent`. `depth` counts the trait
/// value types entered, for `target` to read `Bound` levels.
pub(crate) fn layout_depends(
    reader: &Reader<'_>,
    store: &impl Store,
    t: Ty,
    depth: u32,
    target: &impl Fn(Kind, u32) -> bool,
) -> bool {
    let kind = store.kind(t);
    if target(kind, depth) {
        return true;
    }
    let any = |l: crate::List| {
        (0..store.len(l)).any(|k| layout_depends(reader, store, store.at(l, k), depth, target))
    };
    match kind {
        Kind::Std(Std::Ptr, _) => false,
        Kind::Adt(id, l) => {
            let free = layout_independent_params(reader, id);
            (0..store.len(l)).any(|k| {
                !free.iter().any(|(p, _)| *p as usize == k)
                    && layout_depends(reader, store, store.at(l, k), depth, target)
            })
        }
        Kind::Tuple(l) | Kind::Associated(_, _, l) => any(l),
        Kind::Array(e, _) | Kind::Slice(e) => layout_depends(reader, store, e, depth, target),
        Kind::Exist(body, _) => layout_depends(reader, store, body, depth + 1, target),
        _ => false,
    }
}

/// The body of a trait value type with its own binders (index 0) replaced
/// by `witnesses`, and the binders of enclosing ones moved one level in.
pub(crate) fn open_exist(store: &mut impl Store, t: Ty, witnesses: &[Ty], depth: u32) -> Ty {
    match store.kind(t) {
        Kind::Bound(d, i) if d == depth => witnesses.get(i as usize).copied().unwrap_or(t),
        Kind::Bound(d, i) if d > depth => store.mk(Kind::Bound(d - 1, i)),
        Kind::Tuple(l) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::Tuple(l))
        }
        Kind::Adt(id, l) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::Adt(id, l))
        }
        Kind::Std(s, l) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::Std(s, l))
        }
        Kind::Associated(id, m, l) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::Associated(id, m, l))
        }
        Kind::Array(e, n) => {
            let e = open_exist(store, e, witnesses, depth);
            store.mk(Kind::Array(e, n))
        }
        Kind::Slice(e) => {
            let e = open_exist(store, e, witnesses, depth);
            store.mk(Kind::Slice(e))
        }
        Kind::Exist(body, l) => {
            let body = open_exist(store, body, witnesses, depth + 1);
            let l = open_list(store, l, witnesses, depth + 1);
            store.mk(Kind::Exist(body, l))
        }
        Kind::ExistBinder(l, d) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::ExistBinder(l, d))
        }
        Kind::BoundSpec(id, l) => {
            let l = open_list(store, l, witnesses, depth);
            store.mk(Kind::BoundSpec(id, l))
        }
        _ => t,
    }
}

fn open_list(store: &mut impl Store, l: crate::List, witnesses: &[Ty], depth: u32) -> crate::List {
    let parts: Vec<Ty> = (0..store.len(l)).map(|k| store.at(l, k)).collect();
    let parts: Vec<Ty> = parts
        .into_iter()
        .map(|t| open_exist(store, t, witnesses, depth))
        .collect();
    store.mk_list(&parts)
}
