//! The signatures of the program's declarations, as types.
//!
//! Built once, before any body is checked, from the syntax trees and what
//! name resolution found; then only read.

use crate::codes;
use crate::replay::{Reuse, Revisions, SourceCache};
use crate::ty::{
    FastMap, HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOGICAL, IntTy, Interner, Kind, List, Std, Store,
    Ty,
};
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
    /// `T: Logical`: its snapshot is itself (`types.logical.snapshot`)
    #[serde(default)]
    pub logical: bool,
    pub bound_nodes: Vec<u32>,
    /// The default written after `=` (`gen.param.default`), a node of the
    /// declaring file.
    #[serde(default)]
    pub default: Option<u32>,
    /// A function's parameter that a `needs` or `gives` entry mentions: a
    /// call's inference does not fix it (`gen.param.default.call`).
    #[serde(default)]
    pub in_contract: bool,
    /// `T: Closed`: its argument mentions no open name (`gen.any.closed`)
    #[serde(default)]
    pub closed: bool,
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
    /// declared `struct Name(T, ..);`, with fields `0`, `1`, ..
    pub tuple: bool,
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

/// A bound's binding `Tr<N = U>`: the projection `<X as Tr<..>>::N` is
/// `U` wherever the bound is assumed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Equality {
    pub projection: Ty,
    pub value: Ty,
    /// the binding: its file and node
    pub file: FileId,
    pub node: u32,
}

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
    /// The member's own logical parameters, `type Bound<p: Prop>`.
    #[serde(default)]
    pub indices: Vec<AssociatedIndex>,
    pub indexed: bool,
    pub bounds: Vec<TraitApplication>,
    pub value: Option<Ty>,
}

/// A logical parameter of an associated type member.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AssociatedIndex {
    pub name: String,
    /// the token that declares it
    pub decl: u32,
    pub ty: Ty,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TraitSig {
    pub file: FileId,
    pub node: u32,
    pub generics: Vec<Generic>,
    /// Uses the same Self-then-trait parameter scope as member signatures.
    pub bounds: Vec<TraitApplication>,
    /// what the bounds' bindings fix, `T: Tr<N = U>`
    #[serde(default)]
    pub equalities: Vec<Equality>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
}

/// How many of a function's generic parameters are written, those of an
/// enclosing implementation included: the binders of its parameters'
/// `Some` types come after them (`gen.some.param`).
pub(crate) fn written_generics(f: &FnSig) -> usize {
    f.generics.len() - f.some_params as usize
}

/// A binder of the `Some` types in a function's result: its opaque type
/// (`gen.some.result`, `gen.some.opaque`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct OpaqueSig {
    pub name: String,
    /// the binder's token, `u32::MAX` if none
    pub decl: u32,
    /// its bound, each with its opaque type at the function's own
    /// parameters as the receiver
    pub bounds: Vec<TraitApplication>,
    /// what the bound fixes, `S: Iterator<Item = u32>`
    pub equalities: Vec<Equality>,
    pub copy: bool,
    pub maybe_linear: bool,
    pub logical: bool,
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
    /// The type each logical parameter in `generics` is a value of, its
    /// first bound (`p: Prop`), in the same order; `None` for others.
    #[serde(default)]
    pub logical_tys: Vec<Option<Ty>>,
    /// `self`, `&self` or `&mut self`, and the deed of `self`
    pub receiver: Option<(Mode, u32)>,
    /// The argument in an explicit `self: T` receiver. The method owner stays `Self`.
    pub written_receiver: Option<Ty>,
    pub params: Vec<ParamSig>,
    /// Unconditional unit entries in `needs`, in written contract order.
    pub unit_needs: Vec<UnitNeed>,
    /// Deed record entries in `needs`, with types in this signature's scope.
    #[serde(default)]
    pub record_needs: Vec<RecordEntry>,
    /// Deed record outputs, with types in this signature's scope.
    #[serde(default)]
    pub record_gives: Vec<RecordEntry>,
    /// The permission entries of `needs`, then of `gives`, each with its
    /// position in its clause and its type in this signature's scope
    /// (`fn.contract`).
    #[serde(default)]
    pub contract_tys: Vec<RecordEntry>,
    /// the result's type, whatever mode it is returned with: an accessor's
    /// body ends in a place of that type
    pub ret: Ty,
    /// the binders of the `Some` types in the result, each an opaque type
    /// (`gen.some.result`)
    #[serde(default)]
    pub opaques: Vec<OpaqueSig>,
    /// how many of `generics`, at their end, the binders of the
    /// parameters' `Some` types make (`gen.some.param`)
    #[serde(default)]
    pub some_params: u32,
    /// the `Some` types written in the result, in order: their binders
    /// are `opaques`, numbered through them
    #[serde(default)]
    pub somes: Vec<Ty>,
    /// `-> &T` and `-> &mut T` make the function an accessor
    pub ret_mode: Mode,
    /// where the result type is written
    pub ret_span: Option<Span>,
    pub logic: bool,
    /// A `macro fn` (`macro.fn`). Its parameters and result are code:
    /// `e: Expr<T>` is recorded with the type `T`, and the template that
    /// is its body is checked as the body of a function of that signature.
    #[serde(default)]
    pub is_macro: bool,
    /// A function, not a macro, whose signature mentions a code type: it
    /// runs only while the compiler compiles, called from macro code
    /// (`macro.fn`).
    #[serde(default)]
    pub compile_time: bool,
    /// A macro's parameter types and result type as written, which its own
    /// body is checked against: `params` and `ret` are those of a use, in
    /// which `e: Expr<T>` is code of type `T`; in the body `e` is a value
    /// of type `Expr<T>` (`macro.value.code`).
    #[serde(default)]
    pub written: Option<(Vec<Ty>, Ty)>,
    /// The trait a derive macro's result `Impl<S: X>` implements for its
    /// subject's type, `S: X` (`macro.value.impl`).
    #[serde(default)]
    pub declares: Option<TraitApplication>,
    pub permission_step: bool,
    pub owner: Option<ImplId>,
    pub self_ty: Option<Ty>,
    pub trait_owner: Option<ItemId>,
    pub bounds: Vec<TraitApplication>,
    /// what the bounds' bindings fix, `T: Tr<N = U>`
    #[serde(default)]
    pub equalities: Vec<Equality>,
    /// The references in the signature that took defaults.
    #[serde(default)]
    pub filled: Vec<Filled>,
    /// For an open function of a spec, the implementation's copy that
    /// completes it (`mod.spec.restate`, RFC 0051). Its signature is
    /// compared with the copy's; it is neither checked as a body nor
    /// emitted, and the module's item is the copy.
    #[serde(default)]
    pub restated_by: Option<FnId>,
    /// For the implementation's copy of an open function or member of a
    /// spec, the spec's declaration it restates: the reverse of
    /// `restated_by`.
    #[serde(default)]
    pub restates: Option<FnId>,
    /// A method a use of a declaring macro generates (`macro.fn.tier`):
    /// its `file` and `node` are the template's, in the macro's file; its
    /// body is the template's, checked with the macro, and is not checked
    /// again.
    #[serde(default)]
    pub generated: Option<Generated>,
}

/// What a use of a declaring macro generated a declaration from: the use,
/// by its place among the package's uses, its macro, its subject and the
/// macro's template, by the order its templates are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Generated {
    pub use_index: u32,
    /// where the use is written: the file and the node of the macro's
    /// name in its `#[derive(..)]`
    pub site: (FileId, u32),
    pub r#macro: FnId,
    pub subject: ItemId,
    pub template: u32,
    /// what it is known by (`Identities::generated`); none where a
    /// declaration it is read from has none, and then nothing that reads
    /// it is stored
    pub identity: Option<crate::identity::Identity>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct UnitNeed {
    pub position: usize,
    pub node: u32,
    pub mode: Mode,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct RecordEntry {
    pub position: usize,
    pub node: u32,
    pub mode: Mode,
    pub ty: Ty,
}

pub fn unit_need(entry: Node<'_>) -> Option<Mode> {
    if entry.child(K::If).is_some() {
        return None;
    }
    let reference = entry.child(K::RefType);
    let tuple = reference.unwrap_or(entry).child(K::TupleType)?;
    if tuple.children().any(|c| !c.is_token()) {
        return None;
    }
    Some(match reference {
        Some(reference) if reference.child(K::Mut).is_some() => Mode::Mut,
        Some(_) => Mode::Shr,
        None => Mode::Val,
    })
}

pub fn contract_entries(declaration: Node<'_>, clause: K) -> impl Iterator<Item = Node<'_>> {
    declaration
        .child(clause)
        .into_iter()
        .flat_map(|clause| clause.children())
        .filter(|entry| entry.kind() == K::ContractItem)
}

pub enum ContractLabelError<'a> {
    Missing(Node<'a>),
    Unknown(Node<'a>),
    Repeated(Node<'a>),
}

pub fn contract_labels<'a>(
    list: Node<'a>,
    text: &str,
    declared: &[Option<&str>],
) -> Result<Vec<Option<Node<'a>>>, ContractLabelError<'a>> {
    let mut slots = vec![None; declared.len()];
    for entry in list.children().filter(|entry| entry.kind() == K::PermEntry) {
        let label = entry
            .child(K::Ident)
            .ok_or(ContractLabelError::Missing(entry))?;
        let index = declared
            .iter()
            .position(|slot| *slot == Some(label.text(text)))
            .ok_or(ContractLabelError::Unknown(label))?;
        if slots[index].replace(entry).is_some() {
            return Err(ContractLabelError::Repeated(label));
        }
    }
    Ok(slots)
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
    /// The trait's logical arguments, in order (`impl<a: AllocId>
    /// Tagged<a> for Owned<a>`): selection and coherence ignore them
    /// (`gen.impl.coherence`), the typed tree carries them.
    #[serde(default)]
    pub interface_indices: Vec<Ty>,
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    /// what the bounds' bindings fix, `T: Tr<N = U>`
    #[serde(default)]
    pub equalities: Vec<Equality>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
    /// An implementation a use of a declaring macro generates: `file` and
    /// `node` are the template's (`macro.fn.tier`).
    #[serde(default)]
    pub generated: Option<Generated>,
}

impl ImplSig {
    /// Where the implementation is declared as the program sees it: its
    /// module and what reports point at; see [`FnSig::home`].
    pub fn home(&self) -> (FileId, u32) {
        self.generated.map_or((self.file, self.node), |g| g.site)
    }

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

#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct Sigs {
    #[serde(skip)]
    pub(crate) checked_programs: crate::queries::CheckedPrograms,
    /// Which parameters each run-time struct and enum holds inline
    /// (`types.decl.finite`), for the bodies' trait value types
    /// (`gen.any.layout`).
    #[serde(skip)]
    pub(crate) held_inline: crate::finite::HeldInline,
    /// What each struct and enum holds at a call boundary
    /// (`gen.any.fn-type`).
    #[serde(skip)]
    pub(crate) held_at_call: crate::finite::HeldAtCall,
    /// The type each opaque type of a function's `Some` result hides, at
    /// the function's own parameters, once its body is checked
    /// (`gen.some.result`), by function.
    #[serde(skip)]
    pub hidden: FastMap<FnId, Vec<Ty>>,
    /// How many files, from the first, the passes over every declaration
    /// have been through already: a prefix's (`TypesPrefix`). What those
    /// passes find of a declaration there reads only declarations there.
    #[serde(skip)]
    pub(crate) done_files: u32,
    #[serde(skip)]
    pub(crate) invalid_associated_traits: std::collections::HashSet<ItemId>,
    /// The traits that require themselves (`core.check.trait.acyclic`):
    /// no query runs over a program that holds one.
    #[serde(serialize_with = "crate::record::sorted_set")]
    pub(crate) self_requiring_traits: std::collections::HashSet<ItemId>,
    #[serde(skip)]
    pub(crate) short_heads: std::sync::Arc<crate::associated::HeadIndex>,
    pub target: proverb_target::Target,
    /// Every declaration's identity (RFC 0056).
    #[serde(skip)]
    pub identities: std::sync::Arc<crate::identity::Identities>,
    /// Resolved targets of nongeneric extern aliases, for checking/publication.
    #[serde(skip)]
    pub foreign_aliases: crate::record::ItemTable<Ty>,
    pub interner: Interner,
    /// std's `Model` trait (language item `model`), whose `M` is a type's
    /// structural model where no implementation replaces it
    /// (`types.logical.model.replace`)
    #[serde(skip)]
    pub model_trait: Option<ItemId>,
    /// std's `List` (lang item `list`): the model of array and slice
    /// contents
    #[serde(skip)]
    pub list_adt: Option<ItemId>,
    /// std's `unreachable(p: @False) -> !` (lang item `unreachable`), the
    /// one run-time function logical code may call
    /// (`logic.unreachable.logic`)
    #[serde(skip)]
    pub unreachable: Option<ItemId>,
    pub adts: crate::record::ItemTable<AdtSig>,
    pub fns: crate::record::Table<FnSig, crate::record::FnKey>,
    pub traits: crate::record::ItemTable<TraitSig>,
    pub fn_of_item: crate::record::ItemTable<FnId>,
    #[serde(with = "local_functions")]
    pub local_fns: crate::record::Map<crate::record::AtKey, FnId>,
    pub impls: crate::record::Table<ImplSig, crate::record::ImplKey>,
    /// Parameter kinds are declaration facts, read once per collection shard.
    #[serde(skip)]
    pub(crate) coherence_parameters: FastMap<ItemId, Vec<GenericKind>>,
    /// constants and statics
    pub values: crate::record::ItemTable<Ty>,
    /// the parameter types of declared propositions (`logic.prop.decl`)
    #[serde(default)]
    pub props: crate::record::ItemTable<Vec<Ty>>,
    /// the impls whose type is an ADT of the program, by the ADT
    #[serde(skip)]
    pub impls_of: crate::record::Map<crate::record::HeadKey, Vec<ImplId>>,
    /// Named candidates in implementation order. Receiver constraints and
    /// visibility are still checked at the use site.
    #[serde(skip)]
    pub(crate) adt_methods:
        crate::record::Map<crate::record::HeadKey, FastMap<String, Vec<(ImplId, SelectedMethod)>>>,
    /// Every implementation of a resolved trait, including unsupported heads.
    /// Query construction must not scan unrelated packages or discard candidates.
    #[serde(skip)]
    pub(crate) impls_of_trait: crate::record::Map<crate::record::TraitImplsKey, Vec<ImplId>>,
    #[serde(skip)]
    pub primitive_methods:
        crate::record::Map<crate::record::StdKey, FastMap<String, Vec<SelectedMethod>>>,
    /// the names of the functions each trait of the program declares
    pub interface_fns: crate::record::ItemTable<Vec<String>>,
    /// each type alias, by where it is declared
    #[serde(skip)]
    pub aliases: crate::record::ItemTable<(FileId, u32)>,
    /// The default of each type parameter that declares one, lowered in its
    /// declaration's scope, by its file and the token that declares it.
    #[serde(skip)]
    pub defaults: crate::record::Map<crate::record::AtKey, Ty>,
    /// the errors found in declarations, with their files
    #[serde(skip)]
    pub diags: Vec<(FileId, Diagnostic)>,
}

impl Sigs {
    /// Whether the passes over every declaration have been through `file`.
    pub(crate) fn done(&self, file: FileId) -> bool {
        file.0 < self.done_files
    }

    /// An erased record whose nominal head can be used by type queries.
    pub fn erased_permission_head(&self, resolved: &Resolved, id: ItemId) -> bool {
        if !self.erased_permission_record(resolved, id) {
            return false;
        }
        let item = resolved.world.item(id);
        let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
        decl.child(K::Params).is_none()
    }

    /// A logical record with a Core permission layout. Indexed records
    /// additionally need their checked source index terms at each use.
    pub fn erased_permission_record(&self, resolved: &Resolved, id: ItemId) -> bool {
        let Some(adt) = self.adts.get(&id) else {
            return false;
        };
        if !(adt.kind == AdtKind::Struct
            && adt.logical
            && adt.not_discard
            && !adt.copy
            && !adt.foreign
            && adt.generics.iter().all(|p| p.kind == GenericKind::Type)
            && adt.fields.iter().all(|f| f.logical)
            && adt
                .fields
                .iter()
                .any(|f| matches!(self.interner.global_kind(f.ty), Kind::Std(Std::Deed, _))))
        {
            return false;
        }
        let item = resolved.world.item(id);
        let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
        decl.child(K::WhereClause).is_none()
    }

    /// The current deed record schema binds only Charter models and witnesses.
    pub fn charter_layout_models(&self, resolved: &Resolved, adt: &AdtSig) -> bool {
        let mut parameters = std::collections::HashSet::new();
        for bound in &adt.bounds {
            let Kind::Param(parameter) = self.interner.global_kind(bound.receiver) else {
                return false;
            };
            if !bound.arguments.is_empty()
                || !resolved
                    .world
                    .is_std_item(bound.interface, "perm", "Charter")
                || parameter as usize >= adt.generics.len()
            {
                return false;
            }
            parameters.insert(parameter);
        }
        parameters.len() == adt.generics.len()
    }
}

mod local_functions {
    use super::*;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(
        functions: &crate::record::Map<crate::record::AtKey, FnId>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let mut entries: Vec<_> = functions.unrecorded().iter().collect();
        entries.sort_unstable_by_key(|(at, _)| **at);
        serializer.collect_seq(entries)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<crate::record::Map<crate::record::AtKey, FnId>, D::Error> {
        Vec::<((FileId, u32), FnId)>::deserialize(deserializer)
            .map(|values| values.into_iter().collect())
    }
}

/// Whether a name of `std` with no source is a logical type: a generic
/// parameter bounded by one is a logical parameter, and a field of one
/// holds no data. The built-in ones are the types of `std::logical`
/// (`mod.std.builtin`); a declared one says so with `#[derive(Logical)]`.
fn logical_std(def: Option<Def>) -> bool {
    match def {
        Some(Def::Builtin(i)) => {
            let (_, module, standing) = BUILTIN[i as usize];
            module == "logical" && standing == Standing::Type
        }
        _ => false,
    }
}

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
/// The resolved program, read by the checker. Each read records what it
/// consults into the current body's scope (RFC 0056): a file's syntax and
/// names record that file, and the raw resolution records the whole
/// program until the read is narrowed.
#[derive(Clone, Copy)]
pub(crate) struct Reader<'r> {
    resolved: &'r Resolved,
}

impl<'r> Reader<'r> {
    pub fn new(resolved: &'r Resolved) -> Self {
        Self { resolved }
    }

    /// The whole resolved program: a read not narrowed yet.
    #[track_caller]
    pub fn resolved(&self) -> &'r Resolved {
        crate::record::record(crate::record::Dep::Whole);
        self.resolved
    }

    /// The resolved program, read without recording: for code that runs
    /// outside any body's check, or that records what it reads itself.
    pub fn unrecorded(&self) -> &'r Resolved {
        self.resolved
    }

    /// An item: its name, kind, place and visibility.
    pub fn item(&self, id: ItemId) -> &'r proverb_resolve::Item {
        crate::record::record(crate::record::Dep::Item(id));
        self.resolved.world.item(id)
    }

    /// What is known of the standard library: its language items, the
    /// prelude and which modules are std's.
    pub fn std(&self) -> &'r proverb_resolve::World {
        crate::record::record(crate::record::Dep::Std);
        &self.resolved.world
    }

    /// Whether a trait is in scope at a place of a file.
    pub fn trait_in_scope(&self, file: FileId, at: Span, id: ItemId) -> bool {
        // the block imports around `at` are in the body's own text
        crate::record::record(crate::record::Dep::Imports(file));
        crate::record::record(crate::record::Dep::Item(id));
        self.resolved.trait_in_scope(file, at, id)
    }

    /// Whether a file's module is laid out as an organized package.
    pub fn organized(&self, file: FileId) -> bool {
        crate::record::record(crate::record::Dep::Imports(file));
        let world = &self.resolved.world;
        world
            .organized_modules
            .contains_key(&world.file(file).module)
    }

    /// Whether a declaration with this visibility in `file` can be used in
    /// `here`.
    pub fn visibility_permits(&self, vis: Vis, file: FileId, here: FileId) -> bool {
        // the visibility is read with its declaration's header, and the
        // modules of both files are in their identities
        self.resolved.world.visibility_permits(vis, file, here)
    }

    /// A file's text, for the text of its nodes: reading a node records
    /// the declaration that holds it ([`Reader::node`]).
    pub fn text(&self, file: FileId) -> &'r str {
        &self.resolved.world.file(file).text
    }

    /// A file's whole tree: a read of every declaration in it. Prefer
    /// [`Reader::node`].
    pub fn tree(&self, file: FileId) -> &'r proverb_syntax::Tree {
        crate::record::record(crate::record::Dep::File(file));
        &self.resolved.world.file(file).parsed.tree
    }

    /// A node of a file, recorded as a read of the declaration that holds
    /// it. A node reaches only what is under it.
    pub fn node(&self, file: FileId, node: u32) -> proverb_syntax::Node<'r> {
        crate::record::record(crate::record::Dep::At(file, node));
        self.resolved.world.file(file).parsed.tree.node(node)
    }

    /// Whether `at` is in a spec outside every function body, where
    /// `mod.spec.closed` applies (RFC 0051). It reads only the file.
    pub fn in_spec_signature(&self, file: FileId, at: Span) -> bool {
        // Most files hold no spec: answer them without recording, since a
        // body's check depends on its own file already.
        if self.resolved.world.spec_blocks.is_empty() || !self.resolved.world.is_spec_block(file) {
            return false;
        }
        crate::record::record(crate::record::Dep::File(file));
        self.resolved.in_spec_signature(file, at)
    }

    /// For a field of an open struct of a spec, whether the spec lists it;
    /// `None` for any other struct (`mod.spec.fields`). It reads the
    /// struct and the spec's file.
    pub fn listed_in_spec(&self, item: ItemId, field: &str) -> Option<bool> {
        crate::record::record(crate::record::Dep::Item(item));
        let &(spec, node) = self.resolved.world.spec_declarations.get(&item)?;
        crate::record::record(crate::record::Dep::At(spec, node));
        self.resolved.listed_in_spec(item, field)
    }

    /// Whether a file is written inside an implementation (`mod.spec`).
    /// The answer follows the chain of files that declare it, which the
    /// organization of the package fixes: it records nothing.
    pub fn inside_implementation(&self, file: FileId) -> bool {
        self.resolved.inside_implementation(file)
    }

    /// Whether a trait is out of reach of the spec of a file's module
    /// (`mod.spec.closed`): declared inside an implementation, or brought
    /// into scope only by imports written inside one. The answer depends
    /// on the imports of every file of the module, and on the trait.
    pub fn implementation_trait(&self, file: FileId, trait_id: ItemId) -> Option<&'static str> {
        let world = &self.resolved.world;
        let module = world.file(file).module;
        for &f in &world.module(module).files {
            crate::record::record(crate::record::Dep::File(f));
        }
        crate::record::record(crate::record::Dep::Item(trait_id));
        self.resolved.implementation_trait(module, trait_id)
    }

    /// What the name at a token refers to.
    pub fn def(&self, file: FileId, tok: u32) -> Option<Def> {
        crate::record::record(crate::record::Dep::At(file, tok));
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

pub(crate) fn index_binding(reader: &Reader<'_>, file: FileId, arg: Node<'_>) -> Option<u32> {
    if !matches!(arg.kind(), K::PathType | K::PathExpr) || arg.child(K::ValueArgs).is_some() {
        return None;
    }
    let mut segments = arg.children().filter(|node| node.kind() == K::PathSeg);
    let segment = segments.next()?;
    if segments.next().is_some() || segment.child(K::GenericArgs).is_some() {
        return None;
    }
    let name = segment
        .children()
        .find(|node| matches!(node.kind(), K::Ident | K::SelfLower | K::SelfUpper))?;
    match reader.def(file, name.index())? {
        Def::Local(local) => Some(local.decl),
        _ => None,
    }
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
    pub aliases: &'a crate::record::ItemTable<(FileId, u32)>,
    /// aliases being expanded, against a cycle
    pub expanding: Vec<ItemId>,
    /// The binders of the trait value types being lowered, innermost
    /// last: the token that declares each, and its `Hidden` once lowered
    /// (`gen.any.type`).
    pub binders: Vec<Vec<(u32, Option<Ty>)>>,
    /// bounds of type parameters known beside their declarations: those
    /// of the types a destructure introduced (`gen.any.destructure`)
    pub extra_bounds: &'a [TraitApplication],
    /// Where a written reference took a default, for the notes of later
    /// diagnostics (`gen.param.default.call`).
    pub filled: Option<&'a mut Vec<Filled>>,
    /// What the bounds read so far fix, `T: Tr<N = U>`.
    pub equalities: Vec<Equality>,
    /// What a `Some` type written in the type being lowered stands for.
    pub some: SomeAt,
    /// In a template of a declaration, the type each splice in type
    /// position places, by its node (`macro.template.splice`).
    pub spliced: Option<&'a FastMap<u32, Ty>>,
    /// In a macro's result, the bounded arguments `S: X` read so far, each
    /// by its node with its type parameter and bounds
    /// (`macro.value.impl`); `None` where none may be written.
    pub declares: Option<Vec<(u32, Ty, Vec<TraitApplication>)>>,
}

/// What a `Some` type written where a type is lowered stands for
/// (`gen.some.position`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SomeAt {
    /// It may not be written here.
    No,
    /// The signature of a trait's method or of an implementation of one:
    /// an associated type does that job.
    TraitMethod,
    /// A parameter's type: each binder is a type parameter of the
    /// function, among `generics` by its token (`gen.some.param`).
    Param,
    /// A result's type or a `let`'s: a `Kind::Some`, whose binders the
    /// position replaces (`gen.some.result`, `gen.some.let`).
    Value,
}

/// A written type reference whose missing trailing arguments took their
/// defaults (`gen.param.default.type`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Filled {
    pub file: FileId,
    /// the reference as written
    pub at: Span,
    /// the type it stands for
    pub full: Ty,
    /// each argument taken from a default: its position, its parameter's
    /// name, and the type
    pub args: Vec<(usize, String, Ty)>,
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
            // a type the macro's code gives, which the checker of the
            // template found (`macro.template.splice`)
            K::Splice => match self.spliced.and_then(|m| m.get(&n.index())) {
                Some(&t) => t,
                None => self.unknown(),
            },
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
            // the proposition is outside the type's identity; it is typed
            // where the proof is checked
            K::ProofType => self.mk(Kind::Proof),
            K::ArrowType => {
                let mut parts = n.children().filter(|c| is_type_node(c.kind()));
                let (Some(a), Some(b)) = (parts.next(), parts.next()) else {
                    return self.unknown();
                };
                let a = self.ty(a);
                let b = self.ty(b);
                self.mk(Kind::Arrow(a, b))
            }
            // `fn(P1, .., Pn) -> R` (`fn.pointer`): a parameter keeps its
            // mode; the result is a value, `()` when it is not written
            // no `Some` inside a function pointer type (`gen.some.position`)
            K::FnType if self.some != SomeAt::No => {
                let around = std::mem::replace(&mut self.some, SomeAt::No);
                let t = self.ty(n);
                self.some = around;
                t
            }
            K::FnType => {
                let ext = n.child(K::Extern).is_some();
                let mut params = Vec::new();
                let mut result = None;
                let mut after_arrow = false;
                for c in n.children() {
                    match c.kind() {
                        K::Arrow => after_arrow = true,
                        // a C function takes its parameters by value
                        // (`trust.abi.definition`)
                        K::RefType if !after_arrow && !ext => {
                            let mutable = c.child(K::Mut).is_some();
                            let inner = match c.children().find(|x| is_type_node(x.kind())) {
                                Some(t) => self.ty(t),
                                None => self.unknown(),
                            };
                            params.push(self.mk(Kind::Lent(inner, mutable)));
                        }
                        k if is_type_node(k) && after_arrow => result = Some(self.ty(c)),
                        k if is_type_node(k) => params.push(self.ty(c)),
                        _ => {}
                    }
                }
                let result = match result {
                    Some(r) => r,
                    None => {
                        let l = self.interner.mk_list(&[]);
                        self.mk(Kind::Tuple(l))
                    }
                };
                let l = self.interner.mk_list(&params);
                self.mk(Kind::FnPtr(l, result, ext))
            }
            // closures: not this stage's yet
            K::ClosureType => self.unknown(),
            _ => self.unknown(),
        }
    }

    /// `Any<|S: B, ..| -> Body>` (`gen.any.type`): one interned type, whose
    /// binders are found by position and whose bounds are sorted, so that
    /// two trait value types equal up to renaming are one type. Name
    /// resolution has reported a malformed argument (`syntax.any.type`).
    fn any_type(&mut self, n: Node<'r>) -> Ty {
        self.trait_value(n, false)
    }

    /// `Some<|S: B, ..| -> Body>` (`gen.some.type`), where the position
    /// allows one (`gen.some.position`): read as `Any` is, into a
    /// `Kind::Some` whose binders the position replaces; in a parameter's
    /// type each binder is a type parameter of the function
    /// (`gen.some.param`).
    fn some_type(&mut self, n: Node<'r>) -> Ty {
        if self.some == SomeAt::TraitMethod {
            self.args(n);
            return self.error(
                Diagnostic::new(
                    codes::SOME_TYPE,
                    "a trait method's signature cannot mention a `Some` type",
                    n.span(),
                    "in a trait method's signature",
                )
                .note("each implementation of the trait would hide its own type, and a call through a bound could not know which")
                .help("declare an associated type in the trait, bounded as the `Some` binder is, and name it here"),
            );
        }
        if self.some == SomeAt::No {
            self.args(n);
            return self.error(
                Diagnostic::new(
                    codes::SOME_TYPE,
                    "a `Some` type cannot be written here",
                    n.span(),
                    "not allowed here",
                )
                .note("a `Some` type may be the type of a function's parameter or result, or of a `let`, or part of one")
                .help("a value whose hidden type is chosen when the program runs is an `Any`"),
            );
        }
        let at = self.some;
        let ty = self.trait_value(n, true);
        let Kind::Some(binders, body) = self.interner.kind(ty) else {
            return ty;
        };
        if at == SomeAt::Value {
            return ty;
        }
        // each binder is the type parameter its token declares
        let tokens = some_binder_tokens(n);
        let params: Vec<Ty> = (0..self.interner.len(binders))
            .map(|i| {
                match tokens
                    .get(i)
                    .and_then(|&t| self.generics.iter().position(|g| g.decl == t))
                {
                    Some(p) => self.mk(Kind::Param(p as u32)),
                    None => self.unknown(),
                }
            })
            .collect();
        instantiate(&mut *self.interner, body, &params, 0)
    }

    /// `Any` or, when `some` is set, `Some`.
    fn trait_value(&mut self, n: Node<'r>, some: bool) -> Ty {
        let form = last_args(n).and_then(|a| {
            let mut args = a.children().filter(|c| !c.is_token());
            let first = args.next()?;
            (args.next().is_none() && first.kind() == K::ClosureType).then_some(first)
        });
        let Some(form) = form else {
            self.args(n);
            return self.unknown();
        };
        let params: Vec<Node<'r>> = form.children().filter(|c| c.kind() == K::Param).collect();
        let names: Option<Vec<Node<'r>>> = params.iter().map(|p| p.child(K::Ident)).collect();
        let body = form
            .children()
            .skip_while(|c| c.kind() != K::Arrow)
            .find(|c| is_type_node(c.kind()));
        let (Some(names), Some(body)) = (names, body) else {
            return self.unknown();
        };
        if names.is_empty() {
            return self.unknown();
        }
        let text = self.reader.text(self.file);
        // no `Some` is written inside another trait value type
        let around = std::mem::replace(&mut self.some, SomeAt::No);
        self.binders
            .push(names.iter().map(|n| (n.index(), None)).collect());
        let mut binders = Vec::with_capacity(params.len());
        for (i, (p, name)) in params.iter().zip(&names).enumerate() {
            let hidden = self.hidden(*p, i as u32, name.text(text));
            if let Some(innermost) = self.binders.last_mut() {
                innermost[i].1 = Some(hidden);
            }
            binders.push(hidden);
        }
        let body_ty = self.ty(body);
        self.binders.pop();
        self.some = around;
        if some
            && let Some(i) = binders
                .iter()
                .position(|&b| matches!(self.interner.kind(b), Kind::HiddenValue(_)))
        {
            let name = names[i].text(text);
            return self.error(
                Diagnostic::new(
                    codes::SOME_TYPE,
                    format!("`{name}` is a logical binder, and a `Some` has only type binders"),
                    params[i].span(),
                    "a logical binder",
                )
                .note("a `Some` hides types, which the compiler knows where it compiles the code; a logical value is hidden by an `Any`"),
            );
        }
        for (i, (name, &binder)) in names.iter().zip(&binders).enumerate() {
            if matches!(self.interner.kind(binder), Kind::HiddenValue(_)) {
                continue;
            }
            let (outside, inside, unknown) = occurrences(&*self.interner, body_ty, 0, i as u32);
            // a part this stage does not know may hold it
            if !outside && !unknown {
                let name = name.text(text);
                let what = if inside {
                    format!("`{name}` occurs only inside a projection in the body")
                } else {
                    format!("`{name}` does not occur in the body")
                };
                return self.error(
                    Diagnostic::new(codes::TRAIT_VALUE_TYPE, what, body.span(), "the body")
                        .note("a trait value is a value of its body with each hidden type replaced; a type the body does not hold could be anything, so its implementations could not be found")
                        .help(format!("make the body hold `{name}`, as in `Box<{name}>`")),
                );
            }
        }
        let l = self.interner.mk_list(&binders);
        if some {
            return self.mk(Kind::Some(l, body_ty));
        }
        let ty = self.mk(Kind::Any(l, body_ty));
        self.interner.written(ty, self.file, form.index());
        ty
    }

    /// The binder a token declares among those around: how many trait
    /// value types out, its position, and its `Hidden` once lowered.
    fn binder(&self, decl: u32) -> Option<(u32, u32, Option<Ty>)> {
        self.binders
            .iter()
            .rev()
            .enumerate()
            .find_map(|(depth, names)| {
                let i = names.iter().position(|&(d, _)| d == decl)?;
                Some((depth as u32, i as u32, names[i].1))
            })
    }

    /// One binder of a trait value type, at position `i`: a `Hidden` type
    /// with its sorted bound, or a `HiddenValue` when a bound is a logical
    /// type.
    fn hidden(&mut self, p: Node<'r>, i: u32, name: &str) -> Ty {
        let nodes: Vec<u32> = match p.child(K::Bounds) {
            Some(bounds) => bounds
                .children()
                .filter(|b| b.kind() == K::Bound)
                .map(|b| b.index())
                .collect(),
            None => vec![p.index()],
        };
        let mut flags = 0u8;
        for &node in &nodes {
            let bound = self.reader.node(self.file, node);
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let def = last_segment(path).and_then(|t| self.reader.def(self.file, t.index()));
            if logical_std(def) || def.is_some_and(|d| logical_bound(self.reader, d)) {
                let t = self.ty(path);
                return self.mk(Kind::HiddenValue(t));
            }
            match std_name(def).map(|(name, _, _)| name) {
                Some("Copy") => flags |= HIDDEN_COPY,
                Some("Discard") if bound.child(K::Question).is_some() => flags |= HIDDEN_LINEAR,
                Some("Logical") => flags |= HIDDEN_LOGICAL,
                _ => {}
            }
        }
        let receiver = self.mk(Kind::BoundVar(0, i));
        let outer = std::mem::take(&mut self.equalities);
        let mut traits = self.requirements(receiver, &nodes);
        let equalities = std::mem::replace(&mut self.equalities, outer);
        traits.sort_by_key(|t| t.interface);
        if let Some(twice) = traits.windows(2).find(|w| w[0].interface == w[1].interface) {
            let tr = self.reader.item(twice[0].interface).name.clone();
            self.error(
                Diagnostic::new(
                    codes::TRAIT_VALUE_TYPE,
                    format!("the bound of `{name}` names `{tr}` twice"),
                    p.span(),
                    "one trait, two times",
                )
                .note("a hidden type's bound names each trait once, so each trait has one member table")
                .help(format!("declare a trait with each use of `{tr}` as a supertrait, and bound `{name}` by it")),
            );
        }
        traits.dedup_by_key(|t| t.interface);
        let mut entries: Vec<Ty> = traits
            .iter()
            .map(|t| {
                let l = self.interner.mk_list(&t.arguments);
                self.mk(Kind::Trait(t.interface, l))
            })
            .collect();
        // each equality fixes one associated type of one trait
        let mut fixed: Vec<(Option<(ItemId, u32)>, Ty)> = equalities
            .iter()
            .map(|e| {
                let key = match self.interner.kind(e.projection) {
                    Kind::Associated(id, member, _) => Some((id, member)),
                    _ => None,
                };
                (key, self.mk(Kind::Equal(e.projection, e.value)))
            })
            .collect();
        fixed.sort_by_key(|(key, _)| *key);
        entries.extend(fixed.into_iter().map(|(_, t)| t));
        let l = self.interner.mk_list(&entries);
        self.mk(Kind::Hidden(l, flags))
    }

    /// `ModelOf<T>`, which std is still to declare as `<T as Model>::M`:
    /// that projection of std's `Model` (language item `model`).
    fn model_of(&mut self, n: Node<'r>) -> Ty {
        let args = self.args(n);
        let world = self.reader.std();
        let (Some(id), [arg]) = (world.lang_item("model"), args.as_slice()) else {
            return self.unknown();
        };
        let item = world.item(id);
        let member = self
            .reader
            .node(item.file, item.node)
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .find(|m| m.kind() == K::TypeItem)
            .and_then(|m| m.child(K::Ident));
        let Some(member) = member else {
            return self.unknown();
        };
        let list = self.interner.mk_list(&[*arg]);
        self.mk(Kind::Associated(id, member.index(), list))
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
        let item = self.reader.item(id);
        if item.kind != ItemKind::Interface {
            return self.unknown();
        }
        let Some(name) = n.child(K::Ident) else {
            return self.unknown();
        };
        let decl = self.reader.node(item.file, item.node);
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

    fn args(&mut self, path: Node<'r>) -> Vec<Ty> {
        self.generic_arguments(last_args(path))
    }

    fn generic_arguments(&mut self, written: Option<Node<'r>>) -> Vec<Ty> {
        match written {
            Some(args) => args
                .children()
                // a binding `N = U` is not an argument
                .filter(|c| !c.is_token() && c.kind() != K::TypeBinding)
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
                    | K::ArrowType
                    | K::QualifiedType => self.ty(c),
                    K::WherePred => self.bounded_arg(c),
                    // a literal or an expression: a const or logical argument
                    _ => self.unknown(),
                })
                .collect(),
            None => Vec::new(),
        }
    }

    /// Fill the missing trailing arguments of a reference to `owner` with
    /// its parameters' defaults, each lowered where it is declared and with
    /// the earlier arguments in place of their parameters
    /// (`gen.param.default.type`). For a trait, `receiver` is `Self`.
    /// Returns the first parameter left without an argument, which is
    /// unknown.
    pub(crate) fn fill_defaults(
        &mut self,
        owner: ItemId,
        params: &[Generic],
        args: &mut Vec<Ty>,
        receiver: Option<Ty>,
    ) -> Option<usize> {
        let file = self.reader.item(owner).file;
        let mut scope = Vec::new();
        if receiver.is_some() {
            scope.push(self_generic());
        }
        scope.extend(params.iter().cloned());
        let mut missing = None;
        while args.len() < params.len() {
            let i = args.len();
            let p = &params[i];
            let Some(node) = p.default else {
                missing = missing.or(Some(i));
                args.push(self.interner.mk(Kind::Unknown));
                continue;
            };
            let default = self.reader.node(file, node);
            // the default's own errors are reported at its declaration
            let mut scratch = Vec::new();
            let self_param = receiver.map(|_| self.interner.mk(Kind::Param(0)));
            let mut inner = Lower {
                heads: self.heads,
                reader: self.reader,
                interner: &mut *self.interner,
                file,
                generics: &scope,
                scoped_indices: None,
                self_ty: self_param,
                diags: &mut scratch,
                aliases: self.aliases,
                expanding: std::mem::take(&mut self.expanding),
                binders: Vec::new(),
                extra_bounds: &[],
                trait_context: None,
                short_queries: vec![],
                filled: None,
                equalities: Vec::new(),
                some: SomeAt::No,
                spliced: None,
                declares: None,
            };
            let ty = match (p.kind, p.opaque_index) {
                (_, Some(expected)) => inner.index_argument(default, expected),
                (GenericKind::Type, _) => inner.ty(default),
                _ => inner.unknown(),
            };
            self.expanding = inner.expanding;
            let earlier: Vec<Ty> = receiver.into_iter().chain(args.iter().copied()).collect();
            let ty = self.interner.subst(ty, &earlier);
            args.push(ty);
        }
        missing
    }

    /// Record that the reference written at `at` took defaults from `from`
    /// on, standing for `full`.
    fn note_filled(&mut self, at: Span, params: &[Generic], args: &[Ty], from: usize, full: Ty) {
        if from >= args.len() {
            return;
        }
        let file = self.file;
        if let Some(filled) = self.filled.as_deref_mut() {
            filled.push(Filled {
                file,
                at,
                full,
                args: params[from..]
                    .iter()
                    .zip(&args[from..])
                    .enumerate()
                    .map(|(i, (p, &t))| (from + i, p.name.clone(), t))
                    .collect(),
            });
        }
    }

    /// The error for a reference with too few or too many arguments.
    fn wrong_count(&mut self, name: &str, params: &[Generic], given: usize, at: Span) {
        let wanted = params.iter().filter(|p| p.default.is_none()).count();
        let all = params.len();
        let takes = if wanted == all {
            format!("{all} generic argument{}", if all == 1 { "" } else { "s" })
        } else {
            format!("{wanted} to {all} generic arguments")
        };
        let d = Diagnostic::new(
            codes::WRONG_COUNT,
            format!(
                "`{name}` takes {takes}, and {given} {} given",
                if given == 1 { "is" } else { "are" }
            ),
            at,
            format!("{given} here"),
        );
        self.diags.push((self.file, d));
    }

    pub(crate) fn applied_data(&mut self, id: ItemId, written: Option<Node<'r>>, at: Span) -> Ty {
        let item = self.reader.item(id);
        let parameters = generics_of(self.reader, id);
        let args = if parameters.iter().any(|p| p.opaque_index.is_some()) {
            written
                .into_iter()
                .flat_map(|l| l.children())
                .filter(|c| !c.is_token())
                .enumerate()
                .map(|(i, arg)| {
                    if let Some(expected) = parameters.get(i).and_then(|p| p.opaque_index) {
                        self.index_argument(arg, expected)
                    } else {
                        self.ty(arg)
                    }
                })
                .collect()
        } else {
            self.generic_arguments(written)
        };
        let wanted = parameters.len();
        let mut args = args;
        let given = args.len();
        let reference = written.map_or(at, |a| Span::new(at.start, a.span().end));
        let list = written.map_or(at, |a| a.span());
        if given > wanted {
            self.wrong_count(&item.name, &parameters, given, list);
            args.truncate(wanted);
        } else if self
            .fill_defaults(id, &parameters, &mut args, None)
            .is_some()
        {
            self.wrong_count(&item.name, &parameters, given, list);
        }
        args.resize_with(wanted, || self.interner.mk(Kind::Unknown));
        let l = self.interner.mk_list(&args);
        let full = self.mk(Kind::Adt(id, l));
        self.note_filled(reference, &parameters, &args, given, full);
        full
    }

    pub(crate) fn index_argument(&mut self, arg: Node<'r>, expected: ItemId) -> Ty {
        self.index_argument_with_binding(arg, expected, index_binding(self.reader, self.file, arg))
    }

    pub(crate) fn index_argument_with_binding(
        &mut self,
        arg: Node<'r>,
        expected: ItemId,
        binding: Option<u32>,
    ) -> Ty {
        if let Some(decl) = binding {
            // a logical binder of a trait value type around (`gen.any.type`)
            if let Some((depth, i, hidden)) = self.binder(decl)
                && hidden.is_none_or(|h| matches!(self.interner.kind(h), Kind::HiddenValue(_)))
            {
                return self.mk(Kind::BoundVar(depth, i));
            }
            if let Some(&(scope, opaque)) = self.scoped_indices.and_then(|keys| keys.get(&decl))
                && opaque == expected
            {
                return self.mk(Kind::ScopedIndex(scope, opaque));
            }
            if let Some((i, _)) = self.generics.iter().enumerate().find(|(_, parameter)| {
                parameter.decl == decl && parameter.opaque_index == Some(expected)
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
                let node = self.reader.node(self.file, bound);
                node.child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|n| self.reader.def(self.file, n.index()))
                    .is_some_and(|d| {
                        matches!(d, Def::Item(id)
                        if self.reader.item(id).kind == ItemKind::Struct
                            && declared_class(self.reader, id).2)
                    })
            })
        {
            // Fully public logical aggregates still lack a runtime index
            // representation. Keep the earlier source fragment pending;
            // an unknown argument cannot construct a checked indexed shape.
            return self.unknown();
        }
        let expected = &self.reader.item(expected).name;
        self.error(Diagnostic::new(
            codes::MISMATCH,
            format!("expected a logical parameter of type `{expected}` as this index"),
            arg.span(),
            "this is not a parameter of the required logical type",
        ))
    }

    /// `S: X` in type arguments: the type parameter `S`, its bounds kept
    /// for the macro whose result it is written in (`macro.value.impl`).
    fn bounded_arg(&mut self, arg: Node<'r>) -> Ty {
        let misplaced =
            |msg: String, label: &str| Diagnostic::new(codes::MACRO_IMPL, msg, arg.span(), label);
        if self.declares.is_none() {
            return self.error(
                misplaced(
                    "a type argument with a bound is written only in a derive macro's result, `Impl<S: X>`".into(),
                    "not a derive macro's result",
                )
                .note("elsewhere, write the bound on the type parameter: `<S: X>`"),
            );
        }
        let text = self.reader.text(self.file);
        let name = arg
            .child(K::PathType)
            .and_then(|t| {
                let mut segs = t.children().filter(|c| c.kind() == K::PathSeg);
                match (segs.next(), segs.next()) {
                    (Some(seg), None) if seg.child(K::GenericArgs).is_none() => seg.child(K::Ident),
                    _ => None,
                }
            })
            .map_or("", |n| n.text(text));
        let Some(i) = self
            .generics
            .iter()
            .position(|g| g.name == name && g.kind == GenericKind::Type)
        else {
            // a name resolution did not find is reported there
            let found = arg
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|n| self.reader.def(self.file, n.index()));
            if matches!(found, None | Some(Def::Unresolved)) {
                return self.mk(Kind::Error);
            }
            return self.error(misplaced(
                format!("`{name}` is not a type parameter of this macro"),
                "a type parameter of the macro is expected here",
            ));
        };
        let param = self.mk(Kind::Param(i as u32));
        let bounds: Vec<Node<'r>> = arg
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
            .collect();
        if bounds.len() != 1
            || bounds[0].child(K::Question).is_some()
            || bounds[0].child(K::Bang).is_some()
        {
            return self.error(misplaced(
                "a derive macro's result implements one trait, `Impl<S: X>`".into(),
                "one trait is expected here",
            ));
        }
        let nodes: Vec<u32> = bounds.iter().map(|b| b.index()).collect();
        let traits = self.requirements(param, &nodes);
        if let Some(d) = &mut self.declares {
            d.push((arg.index(), param, traits));
        }
        param
    }

    fn requirements(&mut self, receiver: Ty, nodes: &[u32]) -> Vec<TraitApplication> {
        let mut out = vec![];
        for &node in nodes {
            let bound = self.reader.node(self.file, node);
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let Some(last) = last_segment(path) else {
                continue;
            };
            let Some(Def::Item(interface)) = self.reader.def(self.file, last.index()) else {
                continue;
            };
            if self.reader.item(interface).kind != ItemKind::Interface {
                continue;
            }
            let parameters = generics_of(self.reader, interface);
            let mut arguments = if let Some(written) = last_args(path)
                && self.generics.iter().any(|p| p.kind == GenericKind::Logical)
            {
                written
                    .children()
                    .filter(|argument| !argument.is_token() && argument.kind() != K::TypeBinding)
                    .enumerate()
                    .map(|(i, argument)| self.trait_argument(argument, parameters.get(i)))
                    .collect()
            } else {
                self.args(path)
            };
            self.trait_defaults(interface, &parameters, &mut arguments, receiver);
            if let Some(written) = last_args(path) {
                self.bindings(interface, receiver, &arguments, written);
            }
            out.push(TraitApplication {
                interface,
                receiver,
                arguments,
            });
        }
        out
    }

    /// The bindings `N = U` of a bound's trait, written after its
    /// arguments: each fixes one associated type of the trait, once.
    fn bindings(&mut self, interface: ItemId, receiver: Ty, arguments: &[Ty], written: Node<'r>) {
        let item = self.reader.item(interface);
        let declared = self
            .reader
            .node(item.file, item.node)
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|m| m.kind() == K::TypeItem)
            .filter_map(|m| m.child(K::Ident))
            .collect::<Vec<_>>();
        let item_text = self.reader.text(item.file);
        let mut fixed: Vec<(&str, Span)> = Vec::new();
        for binding in written.children().filter(|c| c.kind() == K::TypeBinding) {
            let Some(name) = binding.child(K::Ident) else {
                continue;
            };
            let value = match binding.children().find(|c| is_type_node(c.kind())) {
                Some(t) => self.ty(t),
                None => self.unknown(),
            };
            let text = name.text(self.reader.text(self.file));
            let Some(member) = declared.iter().find(|m| m.text(item_text) == text) else {
                let names = declared
                    .iter()
                    .map(|m| format!("`{}`", m.text(item_text)))
                    .collect::<Vec<_>>();
                let d = Diagnostic::new(
                    codes::NO_MEMBER,
                    format!("`{}` has no associated type `{text}`", item.name),
                    name.span(),
                    "not an associated type of the trait",
                );
                let d = if names.is_empty() {
                    d.note(format!("`{}` declares no associated types", item.name))
                } else {
                    d.note(format!("`{}` declares {}", item.name, names.join(", ")))
                };
                self.error(d);
                continue;
            };
            if let Some(&(_, first)) = fixed.iter().find(|(n, _)| *n == text) {
                self.error(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("`{text}` is fixed twice"),
                        binding.span(),
                        "fixed again",
                    )
                    .also(first, "fixed here")
                    .help("fix each associated type once"),
                );
                continue;
            }
            fixed.push((text, binding.span()));
            let parts = std::iter::once(receiver)
                .chain(arguments.iter().copied())
                .collect::<Vec<_>>();
            let l = self.interner.mk_list(&parts);
            let projection = self.mk(Kind::Associated(interface, member.index(), l));
            self.equalities.push(Equality {
                projection,
                value,
                file: self.file,
                node: binding.index(),
            });
        }
    }

    /// The defaults of a written trait reference's missing arguments
    /// (`gen.param.default.type`). The count of a trait reference's
    /// arguments is not checked by this stage yet; a missing argument
    /// without a default stays unknown.
    pub(crate) fn trait_defaults(
        &mut self,
        interface: ItemId,
        parameters: &[Generic],
        arguments: &mut Vec<Ty>,
        receiver: Ty,
    ) {
        if arguments.len() < parameters.len() {
            self.fill_defaults(interface, parameters, arguments, Some(receiver));
        }
    }

    pub(crate) fn trait_argument(&mut self, node: Node<'r>, parameter: Option<&Generic>) -> Ty {
        if parameter.is_some_and(|p| p.kind == GenericKind::Logical) {
            if matches!(node.kind(), K::PathType | K::PathExpr)
                && node.children().filter(|n| n.kind() == K::PathSeg).count() == 1
                && last_args(node).is_none()
                && node.child(K::ValueArgs).is_none()
                && let Some(Def::Local(local)) =
                    last_segment(node).and_then(|name| self.reader.def(self.file, name.index()))
                && let Some(index) = self
                    .generics
                    .iter()
                    .position(|p| p.kind == GenericKind::Logical && p.decl == local.decl)
            {
                return self.mk(Kind::Param(index as u32));
            }
            return self.unknown();
        }
        if is_type_node(node.kind()) {
            self.ty(node)
        } else {
            self.unknown()
        }
    }
    /// The trait bounds of a declaration: its generic parameters' bounds,
    /// then the predicates of its `where` clause, whatever their receiver
    /// (`gen.trait.assoc-bound`).
    fn bounds(&mut self, decl: Node<'r>) -> Vec<TraitApplication> {
        let mut out = vec![];
        for (i, p) in self.generics.iter().enumerate() {
            let receiver = self.interner.mk(Kind::Param(i as u32));
            out.extend(self.requirements(receiver, &p.bound_nodes));
        }
        for predicate in decl
            .child(K::WhereClause)
            .into_iter()
            .flat_map(|w| w.children())
            .filter(|w| w.kind() == K::WherePred)
        {
            let Some(receiver) = predicate.children().find(|c| is_type_node(c.kind())) else {
                continue;
            };
            let receiver = self.ty(receiver);
            let nodes = predicate
                .child(K::Bounds)
                .into_iter()
                .flat_map(|b| b.children())
                .filter(|b| b.kind() == K::Bound)
                .map(|b| b.index())
                .collect::<Vec<_>>();
            out.extend(self.requirements(receiver, &nodes));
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
                let bound = self.reader.node(self.file, node);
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
            // the member's own logical parameters, `type Bound<p: Prop>`:
            // each one's name, declaring token and type
            let indices = member
                .child(K::Generics)
                .into_iter()
                .flat_map(|g| g.children())
                .filter(|c| !c.is_token())
                .filter_map(|p| {
                    let name = p.child(K::Ident)?;
                    let ty = match p
                        .child(K::Bounds)
                        .into_iter()
                        .flat_map(|b| b.children())
                        .filter(|b| b.kind() == K::Bound)
                        .find_map(|b| b.child(K::PathType))
                    {
                        Some(bound) => self.ty(bound),
                        None => self.unknown(),
                    };
                    Some(AssociatedIndex {
                        name: name.text(self.reader.text(self.file)).into(),
                        decl: name.index(),
                        ty,
                    })
                })
                .collect();
            out.push(AssociatedSig {
                indices,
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
        // only an associated type with logical parameters takes arguments,
        // its index terms, outside its identity (`A::Bound<{P}>`)
        let segs: Vec<Node<'r>> = path.children().filter(|n| n.kind() == K::PathSeg).collect();
        let indexed = segs.len() == 2 && segs[1].child(K::GenericArgs).is_some();
        if path.child(K::ValueArgs).is_some()
            || segs.iter().enumerate().any(|(i, s)| {
                s.child(K::ValueArgs).is_some()
                    || (s.child(K::GenericArgs).is_some() && !(indexed && i == 1))
            })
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
            applications.extend(
                self.extra_bounds
                    .iter()
                    .filter(|b| b.receiver == receiver)
                    .cloned(),
            );
            let nodes = self.generics[i].bound_nodes.clone();
            // Bound arguments are read in the same declaration scope.
            // Recursive short-path queries do not invent an identity.
            for node in nodes {
                let bound = self.reader.node(self.file, node);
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
        // `S::Item` for a hidden type: its bound's traits
        if names.len() == 2
            && let Some(Def::Local(local)) = self.reader.def(self.file, names[0].index())
            && local.kind == LocalKind::Binder
            && let Some((depth, i, Some(hidden))) = self.binder(local.decl)
            && let Kind::Hidden(entries, _) = self.interner.kind(hidden)
        {
            let receiver = self.mk(Kind::BoundVar(depth, i));
            for k in 0..self.interner.len(entries) {
                if let Kind::Trait(interface, args) =
                    self.interner.kind(self.interner.at(entries, k))
                {
                    let arguments = (0..self.interner.len(args))
                        .map(|j| {
                            let t = self.interner.at(args, j);
                            shift(&mut *self.interner, t, depth, 0)
                        })
                        .collect();
                    applications.push(TraitApplication {
                        interface,
                        receiver,
                        arguments,
                    });
                }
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
            let item = self.reader.item(app.interface);
            let declaration = self.reader.node(item.file, item.node);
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
            let logical_parameters = logical_parameters_only(self.reader, item.file, member);
            if indexed && member.child(K::Generics).is_none() && member.child(K::Params).is_none() {
                // a member with no parameters takes no index terms
                self.short_queries.pop();
                let given = segs[1]
                    .child(K::GenericArgs)
                    .map_or(0, |a| a.children().filter(|c| !c.is_token()).count());
                let at = segs[1]
                    .child(K::GenericArgs)
                    .map_or(last.span(), |a| a.span());
                self.wrong_count(name, &[], given, at);
                return self.mk(Kind::Error);
            }
            if (member.child(K::Generics).is_some() || member.child(K::Params).is_some())
                && !(logical_parameters && indexed)
                || indexed && !logical_parameters
            {
                self.short_queries.pop();
                return self.unknown();
            }
            if indexed {
                let declared = read_generics(self.reader, item.file, member, &[]);
                let args = segs[1].child(K::GenericArgs).unwrap();
                let given = args.children().filter(|c| !c.is_token()).count();
                if given != declared.len() {
                    self.short_queries.pop();
                    self.wrong_count(name, &declared, given, args.span());
                    return self.mk(Kind::Error);
                }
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

    fn alive_type(&mut self, item: ItemId, use_site: Node<'r>) -> Ty {
        let declaration = self.reader.item(item);
        let tree = self.reader.tree(declaration.file);
        let Some(parameter) = tree
            .node(declaration.node)
            .child(K::Params)
            .and_then(|p| p.child(K::Param))
            .and_then(|p| p.child(K::PathType))
            .and_then(last_segment)
        else {
            return self.unknown();
        };
        let Some(Def::Item(lifetime)) = self.reader.def(declaration.file, parameter.index()) else {
            return self.unknown();
        };
        if !self
            .reader
            .resolved
            .world
            .is_std_item(lifetime, "lifetime", "Lifetime")
        {
            return self.unknown();
        }
        let args: Vec<_> = use_site
            .child(K::ValueArgs)
            .into_iter()
            .flat_map(|args| args.children())
            .filter(|arg| !arg.is_token())
            .collect();
        let [key] = args.as_slice() else {
            return self.error(Diagnostic::new(
                codes::WRONG_COUNT,
                "`Alive` takes exactly one lifetime key",
                use_site.span(),
                "one key is required",
            ));
        };
        let key = self.index_argument(*key, lifetime);
        let list = self.interner.mk_list(&[key]);
        self.mk(Kind::Std(Std::Alive, list))
    }

    pub(crate) fn path(&mut self, n: Node<'r>) -> Ty {
        let Some(last) = last_segment(n) else {
            return self.unknown();
        };
        let def = self.reader.def(self.file, last.index());
        if let Some(Def::Item(id)) = def
            && self.reader.item(id).kind == ItemKind::Perm
            && self
                .reader
                .resolved
                .world
                .is_std_item(id, "lifetime", "Alive")
        {
            return self.alive_type(id, n);
        }
        if let Some(Def::Item(id)) = def
            && self.reader.item(id).kind == ItemKind::Perm
            // the item read above is std's or not by its identity
            && self.reader.unrecorded().world.is_std_item(id, "perm", "Deed")
        {
            let args = self.args(n);
            if args.len() != 1
                || n.child(K::ValueArgs)
                    .is_none_or(|args| args.children().filter(|arg| !arg.is_token()).count() != 2)
            {
                return self.error(Diagnostic::new(
                    codes::WRONG_COUNT,
                    "`Deed` takes one charter type and two value indices",
                    n.span(),
                    "write `Deed<R>(asset, stake)`",
                ));
            }
            let args = self.interner.mk_list(&args);
            return self.mk(Kind::Std(Std::Deed, args));
        }
        if let Some(arguments) = n.child(K::ValueArgs) {
            let Some(Def::Item(id)) = def else {
                return self.unknown();
            };
            let item = self.reader.item(id);
            let declaration = self.reader.node(item.file, item.node);
            let Some(indices) = declaration.child(K::Params) else {
                return self.unknown();
            };
            if item.kind != ItemKind::Struct || !declared_class(self.reader, id).2 {
                return self.unknown();
            }
            let required = indices.children().filter(|p| p.kind() == K::Param).count();
            let provided = arguments.children().filter(|n| !n.is_token()).count();
            if required != provided {
                return self.error(Diagnostic::new(
                    codes::WRONG_COUNT,
                    format!("wrong number of logical indices for `{}`", item.name),
                    arguments.span(),
                    format!("expected {required}, found {provided}"),
                ));
            }
            // Keep the declaration and ordinary type arguments here. The
            // deed ledger checks the actual terms at construction and transfer.
        }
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
            Some(Def::Builtin(i)) if BUILTIN[i as usize].1 == "logical" => {
                let k = match BUILTIN[i as usize].0 {
                    "Nat" => Kind::Nat,
                    "Int" => Kind::LogicInt,
                    "Prop" => Kind::Prop,
                    "Snap" => {
                        let arg = match self.args(n).first() {
                            Some(&t) => t,
                            None => self.unknown(),
                        };
                        let reader = self.reader;
                        return crate::snap_of(
                            &mut *self.interner,
                            |id| declared_class(reader, id).2,
                            self.generics,
                            arg,
                        );
                    }
                    _ => {
                        self.args(n);
                        return self.unknown();
                    }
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
            Some(Def::Builtin(i)) if BUILTIN[i as usize].1 == "perm" => {
                let s = match BUILTIN[i as usize].0 {
                    "Abort" => Std::Abort,
                    "Heap" => Std::Heap,
                    _ => Std::Globals,
                };
                self.args(n);
                let l = self.interner.mk_list(&[]);
                self.mk(Kind::Std(s, l))
            }
            Some(Def::Builtin(i))
                if (BUILTIN[i as usize].0, BUILTIN[i as usize].1)
                    == proverb_resolve::names::ANY =>
            {
                self.any_type(n)
            }
            Some(Def::Builtin(i))
                if (BUILTIN[i as usize].0, BUILTIN[i as usize].1)
                    == proverb_resolve::names::SOME =>
            {
                self.some_type(n)
            }
            Some(Def::Planned(i)) if PLANNED[i as usize].0 == "ModelOf" => self.model_of(n),
            Some(Def::Builtin(_)) | Some(Def::Planned(_)) => {
                // walk the arguments for their errors
                self.args(n);
                self.unknown()
            }
            Some(Def::Item(id)) => {
                let item = self.reader.item(id);
                match item.kind {
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union => {
                        self.applied_data(id, last_args(n), last.span())
                    }
                    ItemKind::Type => self.alias(id, n),
                    // permissions and propositions are logical
                    ItemKind::Perm | ItemKind::Prop | ItemKind::Interface => self.unknown(),
                    ItemKind::Fn | ItemKind::Macro | ItemKind::Const | ItemKind::Static => {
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
            // a type a destructure introduced is a parameter of its scope
            Some(Def::Local(local))
                if local.kind == LocalKind::Generic || local.kind == LocalKind::Hidden =>
            {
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
            // a binder of a trait value type around (`gen.any.type`)
            Some(Def::Local(local)) if local.kind == LocalKind::Binder => {
                let found = self.binder(local.decl).map(|(depth, i, _)| (depth, i));
                match found {
                    Some((depth, i)) => self.mk(Kind::BoundVar(depth, i)),
                    // a binder of a parameter's `Some`, in its own bound,
                    // is a type parameter of the function (`gen.some.param`)
                    None => match self.generics.iter().position(|g| g.decl == local.decl) {
                        Some(i) => self.mk(Kind::Param(i as u32)),
                        None => self.unknown(),
                    },
                }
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

    /// `type Name<..> = T;`, expanded where it is used.
    pub(crate) fn alias(&mut self, id: ItemId, at: Node<'r>) -> Ty {
        let Some(&(file, node)) = self.aliases.get(&id) else {
            return self.unknown();
        };
        if self.expanding.contains(&id) {
            let name = self.reader.item(id).name.clone();
            let d = Diagnostic::new(
                codes::ALIAS_CYCLE,
                format!("the type `{name}` is defined in terms of itself"),
                at.span(),
                format!("expanding this needs `{name}` again"),
            );
            return self.error(d);
        }
        let mut args = self.args(at);
        let decl = self.reader.node(file, node);
        let declared = read_generics(self.reader, file, decl, &[]);
        if args.len() < declared.len() {
            self.fill_defaults(id, &declared, &mut args, None);
        }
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
        };
        let ty = inner.ty(target);
        self.expanding = inner.expanding;
        self.expanding.pop();
        // the alias's parameters are its arguments here
        self.interner.subst(ty, &args)
    }
}

/// Whether trait `id` has `Logical` among its supertraits, directly or
/// through another trait: its `Self` and a parameter it bounds are then
/// `Logical` (`types.logical.snapshot`).
pub(crate) fn trait_logical(reader: &Reader<'_>, id: ItemId, seen: &mut Vec<ItemId>) -> bool {
    let item = reader.item(id);
    if item.kind != ItemKind::Interface || seen.contains(&id) {
        return false;
    }
    seen.push(id);
    let decl = reader.node(item.file, item.node);
    let Some(bounds) = decl.child(K::Bounds) else {
        return false;
    };
    bounds
        .children()
        .filter(|b| b.kind() == K::Bound && b.child(K::Bang).is_none())
        .filter_map(|b| b.child(K::PathType).and_then(last_segment))
        .filter_map(|t| reader.def(item.file, t.index()))
        .any(|d| match d {
            Def::Item(t) => trait_logical(reader, t, seen),
            d => std_name(Some(d)).is_some_and(|(name, _, _)| name == "Logical"),
        })
}

fn logical_bound(reader: &Reader<'_>, mut def: Def) -> bool {
    let mut seen = Vec::new();
    loop {
        match def {
            Def::Builtin(_) | Def::Planned(_) => {
                return logical_std(Some(def));
            }
            Def::Local(l) => return l.kind == proverb_resolve::LocalKind::Generic,
            Def::Item(id) => {
                if seen.contains(&id) {
                    return false;
                }
                seen.push(id);
                let it = reader.item(id);
                if it.kind == ItemKind::Interface {
                    return false;
                }
                if it.kind != ItemKind::Type {
                    return declared_class(reader, id).2;
                }
                let Some(target) = reader
                    .node(it.file, it.node)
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
        let item = reader.item(id);
        let decl = reader.node(item.file, item.node);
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
/// The default a generic parameter declares after `=`.
pub(crate) fn generic_default(p: Node<'_>) -> Option<Node<'_>> {
    if !matches!(p.kind(), K::GenericParam | K::ConstParam) {
        return None;
    }
    p.children()
        .skip_while(|c| c.kind() != K::Eq)
        .find(|c| !c.is_token())
}

/// The logical parameters of an associated type member, `type Bound<p:
/// Prop>`, for the index terms a projection of it is written with: each
/// with its file, the span of its name and its type.
pub(crate) fn index_parameters<S: Store>(
    lower: &mut Lower<'_, '_, S>,
    interface: ItemId,
    member_token: u32,
) -> Vec<(FileId, Span, Ty)> {
    let item = lower.reader.item(interface);
    let file = item.file;
    let tree = lower.reader.tree(file);
    let Some(member) = tree
        .node(item.node)
        .child(K::ItemList)
        .into_iter()
        .flat_map(|l| l.children())
        .find(|m| {
            m.kind() == K::TypeItem && m.child(K::Ident).is_some_and(|t| t.index() == member_token)
        })
    else {
        return Vec::new();
    };
    let Some(generics) = member.child(K::Generics) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    // a parameter's errors are reported at its declaration
    let mut scratch = Vec::new();
    let mut inner = Lower {
        heads: lower.heads,
        reader: lower.reader,
        interner: &mut *lower.interner,
        file,
        generics: &[],
        scoped_indices: None,
        self_ty: None,
        diags: &mut scratch,
        aliases: lower.aliases,
        expanding: Vec::new(),
        binders: Vec::new(),
        extra_bounds: &[],
        trait_context: None,
        short_queries: vec![],
        filled: None,
        equalities: Vec::new(),
        some: SomeAt::No,
        spliced: None,
        declares: None,
    };
    for p in generics.children().filter(|c| !c.is_token()) {
        let Some(name) = p.child(K::Ident) else {
            continue;
        };
        let ty = match p
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
            .find_map(|b| b.child(K::PathType))
        {
            Some(bound) => inner.ty(bound),
            None => inner.unknown(),
        };
        out.push((file, name.span(), ty));
    }
    out
}

/// The parameters of a declared proposition, `prop Dead(k: Lifetime);`,
/// each its name and its written type. A proposition with type
/// parameters, or a parameter with no type, has none here: its arguments
/// are not checked yet.
pub(crate) fn prop_parameters(decl: Node<'_>) -> Option<Vec<(Node<'_>, Node<'_>)>> {
    if decl.child(K::Generics).is_some() {
        return None;
    }
    let Some(params) = decl.child(K::Params) else {
        return Some(Vec::new());
    };
    params
        .children()
        .filter(|c| c.kind() == K::Param)
        .map(|p| {
            let written = p.children().find(|c| is_type_node(c.kind()))?;
            // the parameter is named before its type
            let name = p
                .child(K::Ident)
                .or_else(|| p.children().find(|c| !c.is_token()))
                .unwrap_or(written);
            Some((name, written))
        })
        .collect()
}

/// Whether an associated type member declares only logical parameters,
/// `type Bound<p: Prop>`: its arguments are index terms, outside its
/// identity.
pub(crate) fn logical_parameters_only(reader: &Reader<'_>, file: FileId, member: Node<'_>) -> bool {
    member.child(K::Params).is_none()
        && member.child(K::Generics).is_some()
        && read_generics(reader, file, member, &[])
            .iter()
            .all(|g| g.kind == GenericKind::Logical)
}

pub(crate) fn read_generics(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    outer: &[Generic],
) -> Vec<Generic> {
    let mut out = outer.to_vec();
    let Some(g) = decl.child(K::Generics) else {
        return out;
    };
    for p in g.children() {
        let Some(name) = p.child(K::Ident) else {
            continue;
        };
        out.push(generic_of(reader, file, p, name));
    }
    out
}

/// The binders' tokens of a `Some` or `Any` type written at `n`.
pub(crate) fn some_binder_tokens(n: Node<'_>) -> Vec<u32> {
    last_args(n)
        .and_then(|a| a.children().find(|c| c.kind() == K::ClosureType))
        .into_iter()
        .flat_map(|form| form.children().filter(|c| c.kind() == K::Param))
        .filter_map(|p| p.child(K::Ident).map(|t| t.index()))
        .collect()
}

/// Whether `n` writes the prelude's `Some` type.
pub(crate) fn is_some_type(reader: &Reader<'_>, file: FileId, n: Node<'_>) -> bool {
    // every `Some` type is written with its binders (`syntax.any.type`):
    // a path without them needs no lookup
    n.kind() == K::PathType
        && last_args(n).is_some_and(|a| a.children().any(|c| c.kind() == K::ClosureType))
        && matches!(
            last_segment(n).and_then(|t| reader.def(file, t.index())),
            Some(Def::Builtin(i)) if (BUILTIN[i as usize].0, BUILTIN[i as usize].1)
                == proverb_resolve::names::SOME
        )
}

/// The type parameters the `Some` types in a function's parameters make
/// (`gen.some.param`), after its written ones: each binder of each, in
/// the order written. A `Some` inside another trait value type is not one
/// (`gen.some.position`).
pub(crate) fn some_param_generics(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
) -> Vec<Generic> {
    let mut out = Vec::new();
    let tree = reader.tree(file);
    for p in decl
        .child(K::Params)
        .into_iter()
        .flat_map(|ps| ps.children())
        .filter(|p| p.kind() == K::Param)
    {
        let mut i = p.index();
        while i < p.end_index() {
            let n = tree.node(i);
            if is_some_type(reader, file, n) {
                for form in last_args(n)
                    .into_iter()
                    .flat_map(|a| a.children())
                    .filter(|c| c.kind() == K::ClosureType)
                {
                    for binder in form.children().filter(|c| c.kind() == K::Param) {
                        if let Some(name) = binder.child(K::Ident) {
                            out.push(generic_of(reader, file, binder, name));
                        }
                    }
                }
                i = n.end_index();
            } else if n.kind() == K::FnType
                || n.kind() == K::PathType
                    && matches!(
                        last_segment(n).and_then(|t| reader.def(file, t.index())),
                        Some(Def::Builtin(b)) if (BUILTIN[b as usize].0, BUILTIN[b as usize].1)
                            == proverb_resolve::names::ANY
                    )
            {
                i = n.end_index();
            } else {
                i += 1;
            }
        }
    }
    out
}

/// A generic parameter, or a binder of a parameter's `Some`, declared by
/// `p`, whose name is `name`.
fn generic_of(reader: &Reader<'_>, file: FileId, p: Node<'_>, name: Node<'_>) -> Generic {
    let text = reader.text(file);
    // a binder of a `Some` with one bound has it in place (`|S: Show|`)
    let written: Vec<Node<'_>> = match p.child(K::Bounds) {
        Some(bounds) => bounds.children().filter(|b| b.kind() == K::Bound).collect(),
        None if p.kind() == K::Param && p.child(K::PathType).is_some() => vec![p],
        None => vec![],
    };
    {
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
            logical: false,
            bound_nodes: written.iter().map(|b| b.index()).collect(),
            default: generic_default(p).map(|d| d.index()),
            in_contract: false,
            closed: false,
        };
        if p.kind() != K::ConstParam {
            for &bound in &written {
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
                        if logical_std(def) {
                            generic.kind = GenericKind::Logical;
                        } else if std == "Discard" && question {
                            generic.maybe_linear = true;
                        } else if std == "Copy" {
                            generic.copy = true;
                        } else if std == "Logical" {
                            generic.logical = true;
                        } else if std == "Closed" {
                            generic.closed = true;
                        }
                    }
                    Some(Def::Item(t)) if trait_logical(reader, t, &mut Vec::new()) => {
                        generic.logical = true;
                    }
                    Some(d) if logical_bound(reader, d) => {
                        generic.kind = GenericKind::Logical;
                        // `Closed` is a class: it leaves the index type alone
                        let others = written
                            .iter()
                            .filter(|b| {
                                let def = b
                                    .child(K::PathType)
                                    .and_then(last_segment)
                                    .and_then(|t| reader.def(file, t.index()));
                                std_name(def).is_none_or(|(n, _, _)| n != "Closed")
                            })
                            .count();
                        if !question
                            && others == 1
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
        generic
    }
}

/// The `Self` of a trait, its parameter 0 inside it.
pub(crate) fn self_generic() -> Generic {
    Generic {
        decl: u32::MAX,
        name: "Self".into(),
        kind: GenericKind::Type,
        opaque_index: None,
        maybe_linear: true,
        copy: false,
        logical: false,
        bound_nodes: Vec::new(),
        default: None,
        in_contract: false,
        closed: false,
    }
}

fn generics_of(reader: &Reader<'_>, id: ItemId) -> Vec<Generic> {
    let item = reader.item(id);
    let decl = reader.node(item.file, item.node);
    read_generics(reader, item.file, decl, &[])
}

/// What the class of a struct, enum or union says: `Copy`, `!Discard`,
/// `Logical`; and where the class is written.
pub(crate) fn declared_class(reader: &Reader<'_>, id: ItemId) -> (bool, bool, bool, Option<Span>) {
    let item = reader.item(id);
    // An open struct of a spec has its classes where the spec writes them
    // (`mod.spec.fields`, RFC 0051).
    let (file, node) = if reader.unrecorded().world.spec_declarations.is_empty() {
        (item.file, item.node)
    } else {
        reader.unrecorded().world.attributed(id)
    };
    let decl = reader.node(file, node);
    // A permission record is logical without saying so.
    let (mut copy, mut not_discard, mut logical) =
        (false, false, proverb_resolve::package::is_perm_record(decl));
    let Some(bounds) = decl.child(K::Bounds) else {
        return (false, false, logical, None);
    };
    for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
        let bang = bound.child(K::Bang).is_some();
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        match last_segment(path)
            .and_then(|n| reader.def(file, n.index()))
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

/// The arguments of the derives of a declaration (`gen.derive.args`): a
/// derive that generates a type, `Model`, takes `derive(..)`, the derives
/// of the generated type; any other derive takes none.
fn derive_arguments(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    if let Some(bounds) = decl.child(K::Bounds) {
        derive_list_arguments(reader, file, bounds, diags);
    }
}

/// The arguments of the derives of one list, and of the lists in them.
fn derive_list_arguments(
    reader: &Reader<'_>,
    file: FileId,
    list: Node<'_>,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    let text = reader.text(file);
    for bound in list.children().filter(|b| b.kind() == K::Bound) {
        let (Some(path), Some(args)) = (bound.child(K::PathType), bound.child(K::DeriveArgs))
        else {
            continue;
        };
        for arg in args.children().filter(|a| a.kind() == K::DeriveArg) {
            derive_list_arguments(reader, file, arg, diags);
        }
        let Some(last) = last_segment(path) else {
            continue;
        };
        let name = last.text(text);
        let generates = matches!(
            reader.def(file, last.index()),
            Some(Def::Item(id)) if reader.resolved().world.is_std_item(id, "logical", "Model")
        );
        if !generates {
            diags.push((
                file,
                Diagnostic::new(
                    codes::DERIVE_ARGUMENT,
                    format!("`{name}` takes no arguments"),
                    args.span(),
                    "arguments of a derive that takes none",
                )
                .note("only a derive that generates a type, such as `Model`, takes arguments: `derive(..)`, the derives of the type it generates")
                .help(format!("write `{name}` alone")),
            ));
            continue;
        }
        for arg in args.children().filter(|a| a.kind() == K::DeriveArg) {
            let Some(word) = arg.child(K::Ident) else {
                continue;
            };
            if word.text(text) != "derive" {
                diags.push((
                    file,
                    Diagnostic::new(
                        codes::DERIVE_ARGUMENT,
                        format!("`{name}` takes `derive(..)`, not `{}`", word.text(text)),
                        word.span(),
                        "not an argument of this derive",
                    )
                    .note(format!(
                        "`{name}(derive(..))` names the derives of the type `{name}` generates"
                    ))
                    .help(format!("write `{name}(derive(..))`")),
                ));
            }
        }
    }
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
                    logical_std(def)
                        || std_name(def)
                            .is_some_and(|(_, standing, _)| standing == Standing::Family)
                }
                Some(Def::Item(id)) => {
                    let item = reader.item(id);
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
    collect_with_cache(resolved, threads, None, false, None).0
}

/// The signatures of every file, each reused from `cache` where it can be.
/// With a `prefix` of the files collected alone, as the standard library's
/// are, the program's files are merged after its signatures, which are not
/// collected again.
pub(crate) fn collect_with_cache(
    resolved: &Resolved,
    threads: usize,
    cache: Option<(&dyn SourceCache, &Revisions)>,
    verify: bool,
    prefix: Option<&Merged>,
) -> (Sigs, Reuse, Vec<FileId>) {
    let (sigs, reuse, differs) = collect_merged(resolved, threads, cache, verify, prefix);
    (finish(sigs, resolved), reuse, differs)
}

/// The signatures of a world's files, with what the passes over every
/// declaration derive from them: what a program's files are collected
/// after, and those passes skip (`Sigs::done`).
#[derive(Clone)]
pub struct Merged {
    sigs: Sigs,
    files: usize,
}

impl Merged {
    /// `sigs`, of every file of `resolved`, through those passes.
    pub(crate) fn done(mut sigs: Sigs, resolved: &Resolved) -> Merged {
        let files = resolved.world.files.len();
        sigs.done_files = files as u32;
        // what the passes' queries met: a program's are its own
        sigs.checked_programs = Default::default();
        Merged { sigs, files }
    }
}

fn collect_merged(
    resolved: &Resolved,
    threads: usize,
    cache: Option<(&dyn SourceCache, &Revisions)>,
    verify: bool,
    prefix: Option<&Merged>,
) -> (Sigs, Reuse, Vec<FileId>) {
    // the files the prefix has: the runs start after them
    let done = prefix.map_or(0, |p| p.files);
    let world = &resolved.world;
    // the prefix's heads, then those of the files after it
    let heads = std::sync::Arc::new(match prefix {
        Some(p) => {
            let mut heads = (*p.sigs.short_heads).clone();
            heads.extend(&Reader::new(resolved), done);
            heads
        }
        None => crate::associated::HeadIndex::new(&Reader::new(resolved)),
    });
    let aliases: crate::record::ItemTable<(FileId, u32)> = world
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
    // interner of its own. How the files are cut into runs does not change
    // the merged signatures: `merge` imports them file by file.
    let threads = match threads {
        0 => std::thread::available_parallelism().map_or(1, |t| t.get()),
        t => t,
    };
    let todo = world.files.len() - done;
    let runs = (threads * 4).min(todo).max(1);
    let per = if cache.is_some() {
        1
    } else {
        todo.div_ceil(runs).max(1)
    };
    // what collecting a file may record reads no signatures
    let empty = Sigs::default();
    let current = cache.map(|(_, revisions)| {
        crate::keys::Current::new(resolved, revisions, &empty, [0; 32], false)
    });
    let cache = cache.map(|(cache, _)| cache);
    let parts = proverb_resolve::in_parallel(todo.div_ceil(per), threads, |r| {
        let start = done + r * per;
        let end = (start + per).min(world.files.len());
        let mut sigs = Sigs {
            short_heads: heads.clone(),
            ..Default::default()
        };
        // with a cache, each run is one file (`per` is 1), filed by the
        // file's text and what collecting it read (RFC 0056)
        if let Some((cache, current)) = cache.zip(current.as_ref()) {
            let file = FileId(start as u32);
            let shard = crate::replay::Shard::new(resolved, current, file);
            if let Some(mut previous) = shard.lookup(cache)
                && previous.interner.standalone()
            {
                let mut differs = false;
                if verify {
                    // the same signatures as collecting afresh, or a
                    // reported difference
                    collect_file(&mut sigs, resolved, &aliases, &items_of[start], file);
                    if shard.encode(&sigs) != shard.encode(&previous) {
                        differs = true;
                        previous = sigs;
                    }
                }
                check_class_arguments(&mut previous, &Reader::new(resolved), file);
                return (previous, true, differs);
            }
            let ((), deps) = crate::record::scoped(|| {
                collect_file(&mut sigs, resolved, &aliases, &items_of[start], file);
            });
            if sigs.diags.is_empty() {
                shard.store(cache, &sigs, &deps);
            }
            check_class_arguments(&mut sigs, &Reader::new(resolved), file);
            return (sigs, false, false);
        }
        for (i, items) in items_of.iter().enumerate().skip(start).take(per) {
            collect_file(&mut sigs, resolved, &aliases, items, FileId(i as u32));
        }
        for index in start..end {
            check_class_arguments(&mut sigs, &Reader::new(resolved), FileId(index as u32));
        }
        (sigs, false, false)
    });
    let mut reuse = Reuse::default();
    let mut differs = Vec::new();
    let sigs = merge(
        prefix.map(|p| p.sigs.clone()).unwrap_or_default(),
        parts
            .into_iter()
            .enumerate()
            .map(|(i, (sigs, hit, differ))| {
                reuse.record(hit);
                if differ {
                    differs.push(FileId((done + i) as u32));
                }
                sigs
            }),
        aliases,
        |id| world.item(id).file,
    );
    let mut sigs = sigs;
    sigs.short_heads = heads;
    (sigs, reuse, differs)
}

/// What is derived from the merged signatures of every file.
fn finish(mut sigs: Sigs, resolved: &Resolved) -> Sigs {
    // module specs: restating `impl` blocks join their declared `impl`s
    if crate::specs::fold(&mut sigs, resolved) {
        index_impls(&mut sigs);
    }
    let reader = Reader::new(resolved);
    let mut ids: Vec<_> = sigs.aliases.keys().copied().collect();
    ids.sort_by_key(|id| id.0);
    for id in ids {
        let (file, node) = sigs.aliases[&id];
        if sigs.done(file) {
            continue;
        }
        let decl = reader.node(file, node);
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
        };
        let target = lower.ty(target);
        sigs.foreign_aliases.insert(id, target);
    }
    // Classify after merging the signature shards. The logical record may
    // be declared in a different file from the helper which borrows it.
    let has_deed_record = |ty| {
        matches!(sigs.interner.global_kind(ty), Kind::Adt(item, _)
            if sigs.adts.get(&item).is_some_and(|adt| adt.logical && adt.fields.iter().any(|field|
                matches!(sigs.interner.global_kind(field.ty), Kind::Std(Std::Deed, _)))))
    };
    let done = sigs.done_files;
    for f in sigs.fns.iter_mut().filter(|f| f.file.0 >= done) {
        f.record_needs.retain(|need| has_deed_record(need.ty));
        f.record_gives.retain(|given| has_deed_record(given.ty));
        if !f.logic || f.permission_step {
            continue;
        }
        let returns_record = match sigs.interner.global_kind(f.ret) {
            Kind::Tuple(items) => sigs
                .interner
                .global_list(items)
                .iter()
                .copied()
                .any(has_deed_record),
            _ => has_deed_record(f.ret),
        };
        f.permission_step = returns_record
            || !f.record_needs.is_empty()
            || !f.record_gives.is_empty()
            || f.params.iter().any(|p| has_deed_record(p.ty));
    }
    sigs.model_trait = resolved.world.lang_item("model");
    sigs.list_adt = resolved.world.lang_item("list");
    sigs.unreachable = resolved.world.lang_item("unreachable");
    sigs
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

/// The fields an open struct of a spec lists, with their types in the
/// struct's scope (`mod.spec.fields`, RFC 0051): the struct's item is the
/// implementation's copy, so the spec's declaration is read here.
pub(crate) fn spec_struct(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    id: ItemId,
    file: FileId,
    node: u32,
) -> SpecStruct {
    let decl = reader.tree(file).node(node);
    let text = reader.text(file);
    let generics = read_generics(reader, file, decl, &[]);
    let args: Vec<Ty> = (0..generics.len() as u32)
        .map(|i| sigs.interner.mk(Kind::Param(i)))
        .collect();
    let l = sigs.interner.mk_list(&args);
    let self_ty = sigs.interner.mk(Kind::Adt(id, l));
    let heads = sigs.short_heads.clone();
    let mut diags = Vec::new();
    let mut lower = Lower {
        heads: &heads,
        reader,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        self_ty: Some(self_ty),
        diags: &mut diags,
        aliases: &sigs.aliases,
        expanding: Vec::new(),
        binders: Vec::new(),
        extra_bounds: &[],
        trait_context: None,
        short_queries: vec![],
        filled: None,
        equalities: Vec::new(),
        some: SomeAt::No,
        spliced: None,
        declares: None,
    };
    let mut fields = Vec::new();
    for f in decl
        .child(K::FieldList)
        .into_iter()
        .flat_map(|c| c.children())
        .filter(|f| f.kind() == K::Field)
    {
        let (Some(name), Some(tnode)) = (
            f.child(K::Ident),
            f.children().find(|x| is_type_node(x.kind())),
        ) else {
            continue;
        };
        fields.push((name.text(text).to_string(), lower.ty(tnode), name.span()));
    }
    let bounds = lower.bounds(decl);
    let defaults = generics
        .iter()
        .map(|g| match (g.kind, g.default) {
            (GenericKind::Type, Some(n)) => Some(lower.ty(reader.tree(file).node(n))),
            _ => None,
        })
        .collect();
    // the spec's declaration is lowered only here
    sigs.diags.extend(diags);
    SpecStruct {
        generics,
        bounds,
        defaults,
        fields,
    }
}

/// A type written at the top of a file, outside every generic scope, as
/// signatures lower it.
pub(crate) fn lower_in_file(reader: &Reader<'_>, sigs: &mut Sigs, file: FileId, t: Node<'_>) -> Ty {
    let heads = sigs.short_heads.clone();
    let mut diags = Vec::new();
    Lower {
        heads: &heads,
        reader,
        interner: &mut sigs.interner,
        file,
        generics: &[],
        scoped_indices: None,
        self_ty: None,
        diags: &mut diags,
        aliases: &sigs.aliases,
        expanding: Vec::new(),
        binders: Vec::new(),
        extra_bounds: &[],
        trait_context: None,
        short_queries: vec![],
        filled: None,
        equalities: Vec::new(),
        some: SomeAt::No,
        spliced: None,
        declares: None,
    }
    .ty(t)
}

/// An open struct as its spec declares it (`mod.spec.fields`): its generic
/// parameters, their bounds and type defaults, and the fields it lists.
pub(crate) struct SpecStruct {
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    pub defaults: Vec<Option<Ty>>,
    pub fields: Vec<(String, Ty, Span)>,
}

/// Add the signatures of one file to `sigs`.
fn collect_file(
    sigs: &mut Sigs,
    resolved: &Resolved,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    items: &[ItemId],
    file_id: FileId,
) {
    let reader = Reader::new(resolved);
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
        let (class_file, class_node) = world.attributed(id);
        derive_arguments(
            &reader,
            class_file,
            reader.node(class_file, class_node),
            &mut sigs.diags,
        );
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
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
                            vis: reader
                                .unrecorded()
                                .world
                                .visibility_of(file, f)
                                .min(item.vis),
                            span: name.span(),
                            logical,
                            proof: tnode.kind() == K::ProofType,
                        });
                    }
                }
                // `struct Name(T, ..);`: fields `0`, `1`, .. (`types.struct.tuple`)
                K::TupleFieldList => {
                    for (i, f) in c
                        .children()
                        .filter(|f| f.kind() == K::TupleField)
                        .enumerate()
                    {
                        let Some(tnode) = f.children().find(|x| is_type_node(x.kind())) else {
                            continue;
                        };
                        let logical = logical_type_node(lower.reader, file, tnode);
                        fields.push(FieldSig {
                            name: i.to_string(),
                            ty: lower.ty(tnode),
                            vis: reader.resolved().world.visibility_of(file, f).min(item.vis),
                            span: f.span(),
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
        let bounds = lower.bounds(decl);
        sigs.adts.insert(
            id,
            AdtSig {
                foreign: decl.child(K::Extern).is_some(),
                item: id,
                kind,
                tuple: decl.child(K::TupleFieldList).is_some(),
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
    }

    // the functions traits declare, by name
    for &id in items {
        let item = world.item(id);
        if item.kind != ItemKind::Interface {
            continue;
        }
        let decl = reader.node(item.file, item.node);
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
        let decl = reader.node(item.file, item.node);
        let generics = read_generics(&reader, item.file, decl, &[]);
        let mut outer = vec![Generic {
            decl: u32::MAX,
            name: "Self".into(),
            kind: GenericKind::Type,
            opaque_index: None,
            maybe_linear: true,
            copy: false,
            logical: trait_logical(&reader, id, &mut Vec::new()),
            bound_nodes: vec![],
            default: None,
            in_contract: false,
            closed: false,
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
            // a trait's method has one member table entry, so its own
            // parameters are not specialized: none is `Closed`
            // (`gen.any.closed`)
            for g in sigs.fns[fid.0 as usize].generics[outer.len()..]
                .iter()
                .filter(|g| g.closed)
            {
                let name = reader.node(item.file, g.decl);
                sigs.diags.push((
                    item.file,
                    Diagnostic::new(
                        codes::GENERIC_REQUIREMENT,
                        "a trait method's parameter cannot be bounded `Closed`",
                        name.span(),
                        format!("`{}` is bounded `Closed`", g.name),
                    )
                    .note("a trait method is called through a trait value's member table, which holds one body for every argument")
                    .help(format!("remove `Closed` from the bound of `{}`", g.name)),
                ));
            }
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
        };
        let app = TraitApplication {
            interface: id,
            receiver: self_ty,
            arguments,
        };
        lower.trait_context = Some(app.clone());
        let mut bounds = lower.bounds(decl);
        let inherited = decl
            .child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound)
            .map(|b| b.index())
            .collect::<Vec<_>>();
        bounds.extend(lower.requirements(self_ty, &inherited));
        let equalities = std::mem::take(&mut lower.equalities);
        let associated = lower.associated(decl, Some(&app));
        // what the trait's bounds fix holds in its members too
        for &m in &methods {
            sigs.fns[m.0 as usize]
                .equalities
                .extend(equalities.iter().copied());
        }
        sigs.traits.insert(
            id,
            TraitSig {
                file: item.file,
                node: item.node,
                generics,
                bounds,
                equalities,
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
        let decl = reader.node(item.file, item.node);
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
        };
        let ty = lower.ty(tnode);
        sigs.values.insert(id, ty);
    }

    // declared propositions: their parameters' types
    for &id in items {
        let item = world.item(id);
        if item.kind != ItemKind::Prop {
            continue;
        }
        let decl = reader.node(item.file, item.node);
        let Some(params) = prop_parameters(decl) else {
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
            binders: Vec::new(),
            extra_bounds: &[],
            trait_context: None,
            short_queries: vec![],
            filled: None,
            equalities: Vec::new(),
            some: SomeAt::No,
            spliced: None,
            declares: None,
        };
        let tys = params.iter().map(|&(_, w)| lower.ty(w)).collect();
        sigs.props.insert(id, tys);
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
            K::FnItem | K::MacroItem => vec![top],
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
        let decl = reader.node(file_id, node);
        let f = function(&reader, sigs, aliases, file_id, decl, &[], None, None, None);
        if let Some(name) = decl.child(K::Ident) {
            sigs.local_fns.insert((file_id, name.index()), f);
        }
    }
}

/// The signatures of the files, in their order, as one: each file's types
/// moved into one interner, and its functions and `impl` blocks numbered
/// after those of the files before it.
/// Merge the signatures collected in runs of files, given in file order.
///
/// Each run's types are imported into the merged interner one file at a
/// time, in file order, and within a file in one fixed order (structs and
/// enums, functions, implementations, traits, then constants and statics),
/// and every map is filled in that order. The merged signatures, the number
/// of every type included, are therefore the same however the files were
/// cut into runs, and so however many threads collected them.
/// Merge the signatures of runs of files, after those of `out`'s files.
fn merge(
    mut out: Sigs,
    parts: impl IntoIterator<Item = Sigs>,
    aliases: crate::record::ItemTable<(FileId, u32)>,
    file_of: impl Fn(ItemId) -> FileId,
) -> Sigs {
    // what `out` starts with is indexed already
    let indexed = out.impls.len();
    for part in parts {
        let fn_base = out.fns.len() as u32;
        let impl_base = out.impls.len() as u32;
        let from = &part.interner;
        let mut memo = FastMap::default();
        let into = &mut out.interner;
        let mut mv = |t: Ty| into.import_part(from, t, &mut memo, fn_base);
        let mut adts: Vec<(ItemId, AdtSig)> = part.adts.into_iter().collect();
        adts.sort_by_key(|(id, adt)| (adt.file.0, id.0));
        let mut traits: Vec<(ItemId, TraitSig)> = part.traits.into_iter().collect();
        traits.sort_by_key(|(id, t)| (t.file.0, id.0));
        let mut values: Vec<(ItemId, Ty)> = part.values.into_iter().collect();
        values.sort_by_key(|(id, _)| (file_of(*id).0, id.0));
        let mut props: Vec<(ItemId, Vec<Ty>)> = part.props.into_iter().collect();
        props.sort_by_key(|(id, _)| (file_of(*id).0, id.0));
        let mut fns = part.fns;
        let mut impls = part.impls;
        let mut files: Vec<FileId> = adts
            .iter()
            .map(|(_, a)| a.file)
            .chain(fns.iter().map(|f| f.file))
            .chain(impls.iter().map(|i| i.file))
            .chain(traits.iter().map(|(_, t)| t.file))
            .chain(values.iter().map(|(id, _)| file_of(*id)))
            .chain(props.iter().map(|(id, _)| file_of(*id)))
            .collect();
        files.sort_by_key(|f| f.0);
        files.dedup();
        // Runs collect their files in order, so each list is in file order
        // and is walked once.
        let (mut a, mut n, mut i, mut t, mut v, mut q) = (0, 0, 0, 0, 0, 0);
        for file in files {
            while let Some((_, adt)) = adts.get_mut(a).filter(|(_, adt)| adt.file == file) {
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
                a += 1;
            }
            while let Some(f) = fns.get_mut(n).filter(|f| f.file == file) {
                for p in &mut f.params {
                    p.ty = mv(p.ty);
                }
                for entry in f
                    .record_needs
                    .iter_mut()
                    .chain(&mut f.record_gives)
                    .chain(&mut f.contract_tys)
                {
                    entry.ty = mv(entry.ty);
                }
                f.ret = mv(f.ret);
                if let Some((params, ret)) = &mut f.written {
                    for t in params {
                        *t = mv(*t);
                    }
                    *ret = mv(*ret);
                }
                for s in &mut f.somes {
                    *s = mv(*s);
                }
                if let Some(d) = &mut f.declares {
                    d.receiver = mv(d.receiver);
                    for t in &mut d.arguments {
                        *t = mv(*t);
                    }
                }
                for o in &mut f.opaques {
                    for b in &mut o.bounds {
                        b.receiver = mv(b.receiver);
                        for t in &mut b.arguments {
                            *t = mv(*t);
                        }
                    }
                    for e in &mut o.equalities {
                        e.projection = mv(e.projection);
                        e.value = mv(e.value);
                    }
                }
                for filled in &mut f.filled {
                    filled.full = mv(filled.full);
                    for (_, _, t) in &mut filled.args {
                        *t = mv(*t);
                    }
                }
                f.self_ty = f.self_ty.map(&mut mv);
                f.written_receiver = f.written_receiver.map(&mut mv);
                for t in f.logical_tys.iter_mut().flatten() {
                    *t = mv(*t);
                }
                for b in &mut f.bounds {
                    b.receiver = mv(b.receiver);
                    for t in &mut b.arguments {
                        *t = mv(*t);
                    }
                }
                for e in &mut f.equalities {
                    e.projection = mv(e.projection);
                    e.value = mv(e.value);
                }
                f.owner = f.owner.map(|o| ImplId(o.0 + impl_base));
                n += 1;
            }
            while let Some(imp) = impls.get_mut(i).filter(|imp| imp.file == file) {
                imp.self_ty = mv(imp.self_ty);
                if let Some(args) = &mut imp.interface_args {
                    for arg in args {
                        *arg = mv(*arg);
                    }
                }
                for t in &mut imp.interface_indices {
                    *t = mv(*t);
                }
                for b in &mut imp.bounds {
                    b.receiver = mv(b.receiver);
                    for t in &mut b.arguments {
                        *t = mv(*t);
                    }
                }
                for e in &mut imp.equalities {
                    e.projection = mv(e.projection);
                    e.value = mv(e.value);
                }
                for a in &mut imp.associated {
                    a.value = a.value.map(&mut mv);
                    for index in &mut a.indices {
                        index.ty = mv(index.ty);
                    }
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
                i += 1;
            }
            while let Some((_, tr)) = traits.get_mut(t).filter(|(_, tr)| tr.file == file) {
                for b in &mut tr.bounds {
                    b.receiver = mv(b.receiver);
                    for t in &mut b.arguments {
                        *t = mv(*t);
                    }
                }
                for e in &mut tr.equalities {
                    e.projection = mv(e.projection);
                    e.value = mv(e.value);
                }
                for a in &mut tr.associated {
                    a.value = a.value.map(&mut mv);
                    for index in &mut a.indices {
                        index.ty = mv(index.ty);
                    }
                    for b in &mut a.bounds {
                        b.receiver = mv(b.receiver);
                        for argument in &mut b.arguments {
                            *argument = mv(*argument);
                        }
                    }
                }
                for m in &mut tr.methods {
                    m.0 += fn_base;
                }
                t += 1;
            }
            while let Some((_, ty)) = values.get_mut(v).filter(|(id, _)| file_of(*id) == file) {
                *ty = mv(*ty);
                v += 1;
            }
            while let Some((_, tys)) = props.get_mut(q).filter(|(id, _)| file_of(*id) == file) {
                for ty in tys {
                    *ty = mv(*ty);
                }
                q += 1;
            }
        }
        assert!(
            (a, n, i, t, v, q)
                == (
                    adts.len(),
                    fns.len(),
                    impls.len(),
                    traits.len(),
                    values.len(),
                    props.len()
                ),
            "a run's signatures are in file order"
        );
        let written: Vec<_> = from
            .written
            .iter()
            .map(|&(t, f, n)| (mv(t), f, n))
            .collect();
        for (t, f, n) in written {
            Store::written(&mut out.interner, t, f, n);
        }
        // One insertion at a time, never `extend`: a map's layout, and so
        // the order it is walked in, depends on how much it reserved.
        for (id, adt) in adts {
            out.adts.insert(id, adt);
        }
        out.fns.extend(fns);
        out.impls.extend(impls);
        for (id, tr) in traits {
            out.traits.insert(id, tr);
        }
        for (id, ty) in values {
            out.values.insert(id, ty);
        }
        for (id, tys) in props {
            out.props.insert(id, tys);
        }
        let mut local_fns: Vec<_> = part.local_fns.into_iter().collect();
        local_fns.sort_by_key(|((file, node), _)| (file.0, *node));
        for (local, f) in local_fns {
            out.local_fns.insert(local, FnId(f.0 + fn_base));
        }
        let mut fn_of_item: Vec<_> = part.fn_of_item.into_iter().collect();
        fn_of_item.sort_by_key(|(item, f)| (f.0, item.0));
        for (item, f) in fn_of_item {
            out.fn_of_item.insert(item, FnId(f.0 + fn_base));
        }
        let mut interface_fns: Vec<_> = part.interface_fns.into_iter().collect();
        interface_fns.sort_by_key(|(id, _)| (file_of(*id).0, id.0));
        for (id, names) in interface_fns {
            out.interface_fns.insert(id, names);
        }
        out.diags.extend(part.diags);
    }
    index_impls_from(&mut out, indexed);
    out.aliases = aliases;
    out
}

/// What the `impl`s are found by: each trait's and each type's, and the
/// methods of each type by name. Built once the `impl`s are all known, and
/// again when module specs fold some together (RFC 0051).
pub(crate) fn index_impls(out: &mut Sigs) {
    out.impls_of_trait = Default::default();
    out.impls_of = Default::default();
    out.adt_methods = Default::default();
    out.primitive_methods = Default::default();
    index_impls_from(out, 0);
}

/// `index_impls` for the `impl`s from `from` on, after those before it,
/// which are indexed already: each list keeps `impl` order.
pub(crate) fn index_impls_from(out: &mut Sigs, from: usize) {
    for (i, imp) in out.impls.iter().enumerate().skip(from) {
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
    for (i, imp) in out.impls.iter().enumerate().skip(from) {
        let head = out.interner.global_kind(imp.self_ty);
        // Associated operations on the Deed family dispatch by the
        // declaration; inference still checks the member's full signature.
        let head = if matches!(head, Kind::Std(Std::Deed, _)) {
            Kind::Std(Std::Deed, out.interner.mk_list(&[]))
        } else {
            head
        };
        let primitive = matches!(
            head,
            Kind::Int(_)
                | Kind::Bool
                | Kind::Char
                | Kind::Float(_)
                | Kind::Str
                | Kind::Never
                | Kind::Std(Std::Deed, _)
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
}

fn implementation(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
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
        binders: Vec::new(),
        extra_bounds: &[],
        trait_context: None,
        short_queries: vec![],
        filled: None,
        equalities: Vec::new(),
        some: SomeAt::No,
        spliced: None,
        declares: None,
    };
    let self_ty = match ty_node {
        Some(t) => lower.ty(t),
        None => lower.interner.mk(Kind::Unknown),
    };
    let interface = iface.and_then(|i| {
        let last = last_segment(i)?;
        Some((reader.def(file, last.index())?, last.text(text).to_string()))
    });
    let mut interface_indices = Vec::new();
    let interface_args: Option<Vec<Ty>> = match (iface, interface.as_ref()) {
        (Some(path), Some((Def::Item(id), _))) => {
            let parameters = sigs.coherence_parameters.entry(*id).or_insert_with(|| {
                generics_of(reader, *id)
                    .into_iter()
                    .map(|p| p.kind)
                    .collect()
            });
            let mut args = lower.args(path);
            let declared = generics_of(reader, *id);
            if let Some(written) = last_args(path) {
                let written = written
                    .children()
                    .filter(|c| !c.is_token() && c.kind() != K::TypeBinding);
                for (argument, parameter) in written.zip(&declared) {
                    if parameter.kind == GenericKind::Logical {
                        interface_indices.push(lower.trait_argument(argument, Some(parameter)));
                    }
                }
            }
            lower.trait_defaults(*id, &declared, &mut args, self_ty);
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
    let bounds = lower.bounds(n);
    let equalities = std::mem::take(&mut lower.equalities);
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
    let id = ImplId(sigs.impls.unrecorded().len() as u32);
    sigs.impls.push(ImplSig {
        file,
        node: n.index(),
        self_ty,
        interface,
        interface_args,
        interface_indices,
        generics: generics.clone(),
        bounds,
        equalities,
        methods: Vec::new(),
        associated,
        generated: None,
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
            let decl = reader.item(*iface);
            sigs.fns[fid.0 as usize].vis = decl.vis;
            sigs.fns[fid.0 as usize].visibility_file = decl.file;
        }
        sigs.impls[id.0 as usize].methods.push(fid);
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn function(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    outer: &[Generic],
    self_ty: Option<Ty>,
    owner: Option<ImplId>,
    trait_context: Option<TraitApplication>,
) -> FnId {
    function_spliced(
        reader,
        sigs,
        aliases,
        file,
        n,
        outer,
        self_ty,
        owner,
        trait_context,
        None,
    )
}

/// [`function`] for a declaration a derive generates from a template
/// (`macro.fn.tier`): each splice in its signature is the type `spliced`
/// gives it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn function_spliced(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    outer: &[Generic],
    self_ty: Option<Ty>,
    owner: Option<ImplId>,
    trait_context: Option<TraitApplication>,
    spliced: Option<&crate::ty::FastMap<u32, Ty>>,
) -> FnId {
    let text = reader.text(file);
    let mut generics = read_generics(reader, file, n, outer);
    // where a `Some` type may be written in the signature
    // (`gen.some.position`): each binder of a parameter's is a type
    // parameter after the written ones (`gen.some.param`)
    let some_at = if n.child(K::Logic).is_some() {
        SomeAt::No
    } else if trait_context.is_some() {
        SomeAt::TraitMethod
    } else {
        SomeAt::Param
    };
    let some_params = if some_at == SomeAt::Param {
        let made = some_param_generics(reader, file, n);
        let count = made.len() as u32;
        generics.extend(made);
        count
    } else {
        0
    };
    // the parameters a `needs` or `gives` entry mentions
    let tree = reader.tree(file);
    for clause in n
        .children()
        .filter(|c| matches!(c.kind(), K::Needs | K::Gives))
    {
        for token in (clause.index()..clause.end_index()).map(|i| tree.node(i)) {
            if let Some(Def::Local(local)) = reader.def(file, token.index())
                && local.kind == LocalKind::Generic
                && let Some(g) = generics.iter_mut().find(|g| g.decl == local.decl)
            {
                g.in_contract = true;
            }
        }
    }
    let mut logical_results = Vec::new();
    if reader
        .resolved
        .world
        .in_std(reader.unrecorded().world.file(file).module)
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
                    logical: false,
                    bound_nodes: Vec::new(),
                    default: None,
                    in_contract: false,
                    closed: false,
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
    let permission_step = logic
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
                if reader.item(id).kind == ItemKind::Perm)
            });
    let mut filled = Vec::new();
    let fid = FnId(sigs.fns.unrecorded().len() as u32);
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
        binders: Vec::new(),
        extra_bounds: &[],
        trait_context,
        short_queries: vec![],
        filled: Some(&mut filled),
        equalities: Vec::new(),
        some: SomeAt::No,
        spliced,
        declares: None,
    };
    // in a generated declaration, a type may be placed by a splice
    let written_type = |k: K| is_type_node(k) || (spliced.is_some() && k == K::Splice);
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
                        p.children().find(|c| written_type(c.kind())),
                    ) else {
                        continue;
                    };
                    let (mode, inner) = mode_of(tnode);
                    lower.some = some_at;
                    let ty = match inner {
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    };
                    lower.some = SomeAt::No;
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
    let mut returns_named_deed = false;
    lower.some = match some_at {
        SomeAt::Param => SomeAt::Value,
        other => other,
    };
    // a derive macro's result may say the trait it implements
    if n.kind() == K::MacroItem {
        lower.declares = Some(Vec::new());
    }
    let (ret, ret_mode, ret_span) = match n.child(K::Ret) {
        None => {
            let unit = lower.interner.mk_list(&[]);
            (lower.interner.mk(Kind::Tuple(unit)), Mode::Val, None)
        }
        Some(r) => match r.child(K::NamedRet) {
            Some(named) => {
                // Retain deed carriers and opaque logical result types for
                // ordinary inference. Charter telescopes check their indices
                // and stakes.
                let mut tys = Vec::new();
                let mut mode = Mode::Val;
                for p in named.children().filter(|c| c.kind() == K::Param) {
                    let Some(tnode) = p.children().find(|c| written_type(c.kind())) else {
                        continue;
                    };
                    if p.child(K::Ident)
                        .is_some_and(|name| logical_results.iter().any(|r| r.decl == name.index()))
                    {
                        continue;
                    }
                    let declaration = if tnode.kind() == K::PathType {
                        last_segment(tnode).and_then(|name| reader.def(file, name.index()))
                    } else {
                        None
                    };
                    let deed = matches!(declaration, Some(Def::Item(id))
                        if reader.item(id).kind == ItemKind::Perm
                            && reader.unrecorded().world.is_std_item(id, "perm", "Deed"));
                    returns_named_deed |= logic && deed;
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
            None => match r.children().find(|c| written_type(c.kind())) {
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
    lower.some = SomeAt::No;
    let declared = lower.declares.take().unwrap_or_default();
    // each binder of a `Some` in the result is an opaque type of this
    // function at its own parameters (`gen.some.result`)
    let identity: Vec<Ty> = (0..generics.len())
        .map(|i| lower.interner.mk(Kind::Param(i as u32)))
        .collect();
    let mut hidden = Vec::new();
    let mut somes = Vec::new();
    let ret = hide_result(
        &mut *lower.interner,
        ret,
        fid,
        &identity,
        &mut hidden,
        &mut somes,
    );
    let tokens: Vec<u32> = n
        .child(K::Ret)
        .map(|r| written_some_binders(reader, file, r))
        .unwrap_or_default();
    let mut opaques = Vec::with_capacity(hidden.len());
    for (k, (entries, flags)) in hidden.into_iter().enumerate() {
        let decl = tokens.get(k).copied().unwrap_or(u32::MAX);
        let name = if decl == u32::MAX {
            crate::check::binder_name(0, k as u32)
        } else {
            reader.node(file, decl).text(text).to_string()
        };
        let own = lower.interner.mk_list(&identity);
        let receiver = lower.interner.mk(Kind::Opaque(fid, k as u32, own));
        let mut bounds = Vec::new();
        let mut equalities = Vec::new();
        for e in lower.interner.global_list(entries).to_vec() {
            match lower.interner.kind(e) {
                Kind::Trait(interface, args) => bounds.push(TraitApplication {
                    interface,
                    receiver,
                    arguments: lower.interner.global_list(args).to_vec(),
                }),
                Kind::Equal(projection, value) => equalities.push(Equality {
                    projection,
                    value,
                    file,
                    node: decl,
                }),
                _ => {}
            }
        }
        opaques.push(OpaqueSig {
            name,
            decl,
            bounds,
            equalities,
            copy: flags & HIDDEN_COPY != 0,
            maybe_linear: flags & HIDDEN_LINEAR != 0,
            logical: flags & HIDDEN_LOGICAL != 0,
        });
    }
    // the function gives the hidden type, so it has a body here; a spec
    // declares it, and its implementation gives the body
    // (`gen.some.position`)
    if !opaques.is_empty()
        && n.child(K::Block).is_none_or(|b| crate::check::elided(b))
        && !reader.unrecorded().world.is_spec_block(file)
    {
        lower.diags.push((
            file,
            Diagnostic::new(
                codes::SOME_TYPE,
                "a function whose result is a `Some` type needs a body",
                ret_span.unwrap_or(n.span()),
                "the hidden type comes from the body",
            )
            .note("the type a `Some` result hides is the type of what the body returns, so a function without one has none")
            .help("give the function a body, or write the result's type"),
        ));
    }
    let permission_step = permission_step
        || logic
            && (matches!(
                lower.interner.global_kind(ret),
                Kind::Std(Std::Alive | Std::Deed, _)
            ) || returns_named_deed
                || params.iter().any(|p| {
                    matches!(
                        lower.interner.global_kind(p.ty),
                        Kind::Std(Std::Alive | Std::Deed, _)
                    )
                }));
    let bounds = lower.bounds(n);
    let equalities = std::mem::take(&mut lower.equalities);
    let mut record_entries = |clause| {
        contract_entries(n, clause)
            .enumerate()
            .filter_map(|(position, entry)| {
                let annotation = entry
                    .child(K::RefType)
                    .or_else(|| entry.child(K::PathType))?;
                let (mode, path) = mode_of(annotation);
                let path = path?;
                let name = last_segment(path)?;
                let Def::Item(item) = reader.def(file, name.index())? else {
                    return None;
                };
                if !matches!(reader.item(item).kind, ItemKind::Struct | ItemKind::Type) {
                    return None;
                }
                Some(RecordEntry {
                    position,
                    node: entry.index(),
                    mode,
                    ty: lower.ty(path),
                })
            })
            .collect()
    };
    let record_needs = record_entries(K::Needs);
    let record_gives = record_entries(K::Gives);
    // every permission entry's type; what is wrong with one is reported
    // where it is checked, not here
    let contract_tys = [K::Needs, K::Gives]
        .into_iter()
        .flat_map(|clause| contract_entries(n, clause).enumerate())
        .filter_map(|(position, entry)| {
            if entry.child(K::ProofType).is_some() || entry.child(K::If).is_some() {
                return None;
            }
            let annotation = entry
                .child(K::RefType)
                .or_else(|| entry.child(K::PathType))?;
            let (mode, path) = mode_of(annotation);
            let path = path?;
            let ty = lower.ty(path);
            Some(RecordEntry {
                position,
                node: entry.index(),
                mode,
                ty,
            })
        })
        .collect();
    let unit_needs = contract_entries(n, K::Needs)
        .enumerate()
        .filter_map(|(position, entry)| {
            Some(UnitNeed {
                position,
                node: entry.index(),
                mode: unit_need(entry)?,
            })
        })
        .collect();
    let logical_tys = generics
        .iter()
        .map(|g| {
            if g.kind != GenericKind::Logical || g.opaque_index.is_some() {
                return None;
            }
            let bound = reader.node(file, *g.bound_nodes.first()?);
            Some(lower.ty(bound.child(K::PathType)?))
        })
        .collect();
    let is_macro = n.kind() == K::MacroItem;
    let code_types = code_types(&reader.resolved.world);
    let compile_time = !is_macro
        && !logic
        && !code_types.is_empty()
        && (params
            .iter()
            .any(|p| mentions_code(&sigs.interner, &code_types, p.ty))
            || mentions_code(&sigs.interner, &code_types, ret)
            || receiver.is_some()
                && written_receiver
                    .or(self_ty)
                    .is_some_and(|t| mentions_code(&sigs.interner, &code_types, t)));
    let mut ret = ret;
    // the signature as written, which the macro's own body is checked
    // against
    let written = is_macro.then(|| (params.iter().map(|p| p.ty).collect::<Vec<_>>(), ret));
    if is_macro {
        // `Expr<T>` in a macro's signature is code of type `T` at a use; a
        // parameter of a literal type takes a constant argument
        // (`macro.use.params`)
        let world = &reader.resolved.world;
        let expr = world.lang_item("macros.expr");
        // a declaring macro's subject and what it declares
        // (`macro.value.decl`, `macro.template`): kept as written, since
        // such a macro is used by `derive`, not called with code
        let subjects = ["macros.struct"].map(|n| world.lang_item(n));
        let declared = [
            "macros.items",
            "macros.struct",
            "macros.impl",
            "macros.fields",
        ]
        .map(|n| world.lang_item(n));
        let mut code = |ty: Ty, span: Span, result: bool| match sigs.interner.global_kind(ty) {
            Kind::Adt(id, args) if Some(id) == expr => sigs.interner.global_list(args)[0],
            Kind::Adt(id, _) if !result && subjects.contains(&Some(id)) => ty,
            Kind::Adt(id, _) if result && declared.contains(&Some(id)) => ty,
            Kind::Unknown => ty,
            Kind::Int(_) | Kind::Bool | Kind::Char if !result => ty,
            _ => {
                let (what, forms) = if result {
                    (
                        "the result",
                        "`Expr<T>`, `Items`, `Struct`, `Impl<S>` or `Fields`",
                    )
                } else {
                    (
                        "a parameter",
                        "`Expr<T>`, `Struct<S>`, an integer, a `bool` or a `char`",
                    )
                };
                sigs.diags.push((
                    file,
                    Diagnostic::new(
                        codes::MACRO_NOT_BUILT,
                        format!("{what} of a macro is {forms} for now"),
                        span,
                        "not built yet",
                    )
                    .note("macros that take or give other values are not built yet"),
                ));
                sigs.interner.mk(Kind::Unknown)
            }
        };
        for p in &mut params {
            p.ty = code(p.ty, p.span, false);
        }
        ret = code(ret, ret_span.unwrap_or(n.span()), true);
    }
    // `Impl<S: X>`: the one trait the macro's templates implement for the
    // subject's type (`macro.value.impl`)
    let impl_item = reader.resolved.world.lang_item("macros.impl");
    let declares = match declared.as_slice() {
        [] => None,
        [(node, param, traits)] => {
            let of_impl = matches!(sigs.interner.global_kind(ret),
                Kind::Adt(id, args) if Some(id) == impl_item
                    && sigs.interner.global_list(args).first() == Some(param));
            if of_impl {
                traits.first().cloned()
            } else {
                let span = reader.node(file, *node).span();
                sigs.diags.push((
                    file,
                    Diagnostic::new(
                        codes::MACRO_IMPL,
                        "a type argument with a bound is written only as the argument of the result `Impl`",
                        span,
                        "not the argument of `Impl`",
                    ),
                ));
                None
            }
        }
        [_, rest @ ..] => {
            for (node, _, _) in rest {
                let span = reader.node(file, *node).span();
                sigs.diags.push((
                    file,
                    Diagnostic::new(
                        codes::MACRO_IMPL,
                        "a derive macro's result implements one trait, `Impl<S: X>`",
                        span,
                        "a second bound",
                    ),
                ));
            }
            None
        }
    };
    let id = FnId(sigs.fns.unrecorded().len() as u32);
    sigs.fns.push(FnSig {
        name: name.map_or_else(String::new, |n| n.text(text).to_string()),
        file,
        node: n.index(),
        name_span: name.map_or(n.span(), |n| n.span()),
        // the file's own declaration, which its text covers
        vis: reader.unrecorded().world.visibility_of(file, n),
        visibility_file: file,
        generics,
        logical_results,
        logical_tys,
        receiver,
        written_receiver,
        params,
        unit_needs,
        record_needs,
        record_gives,
        contract_tys,
        ret,
        opaques,
        some_params,
        somes,
        ret_mode,
        ret_span,
        logic,
        is_macro,
        compile_time,
        written,
        declares,
        permission_step,
        owner,
        self_ty,
        trait_owner: None,
        bounds,
        equalities,
        filled,
        restated_by: None,
        restates: None,
        generated: None,
    });
    id
}

impl FnSig {
    /// Where the function is declared as the program sees it: its module
    /// and what reports point at. A generated method's is the use that
    /// generated it, beside its subject; its `file` and `node` are the
    /// template's syntax (`macro.fn.tier`).
    pub fn home(&self) -> (FileId, u32) {
        self.generated.map_or((self.file, self.node), |g| g.site)
    }

    /// The result type the function's own body is checked against.
    pub fn own_ret(&self) -> Ty {
        self.written.as_ref().map_or(self.ret, |w| w.1)
    }
}

/// `ty`, a function's result type, with each binder of each `Some` in it
/// replaced by its opaque type at `args` (`gen.some.result`); each binder's
/// bound entries, with those types in place, and classes are pushed to
/// `out`, in order.
fn hide_result(
    store: &mut impl Store,
    ty: Ty,
    f: FnId,
    args: &[Ty],
    out: &mut Vec<(List, u8)>,
    somes: &mut Vec<Ty>,
) -> Ty {
    let each = |store: &mut _, l: List, out: &mut Vec<(List, u8)>, somes: &mut Vec<Ty>| {
        let parts: Vec<Ty> = (0..Store::len(store, l))
            .map(|k| {
                let t = Store::at(store, l, k);
                hide_result(store, t, f, args, out, somes)
            })
            .collect();
        Store::mk_list(store, &parts)
    };
    let kind = match store.kind(ty) {
        Kind::Some(binders, body) => {
            somes.push(ty);
            let first = out.len() as u32;
            let arguments = store.mk_list(args);
            let n = store.len(binders);
            let opaque: Vec<Ty> = (0..n as u32)
                .map(|k| store.mk(Kind::Opaque(f, first + k, arguments)))
                .collect();
            for k in 0..n {
                let (entries, flags) = match store.kind(store.at(binders, k)) {
                    Kind::Hidden(entries, flags) => (entries, flags),
                    _ => (store.mk_list(&[]), 0),
                };
                let parts: Vec<Ty> = (0..store.len(entries))
                    .map(|j| {
                        let e = store.at(entries, j);
                        instantiate(store, e, &opaque, 0)
                    })
                    .collect();
                let entries = store.mk_list(&parts);
                out.push((entries, flags));
            }
            return instantiate(store, body, &opaque, 0);
        }
        Kind::Tuple(l) => Kind::Tuple(each(store, l, out, somes)),
        Kind::Adt(id, l) => Kind::Adt(id, each(store, l, out, somes)),
        Kind::Std(s, l) => Kind::Std(s, each(store, l, out, somes)),
        Kind::Associated(id, m, l) => Kind::Associated(id, m, each(store, l, out, somes)),
        Kind::Array(t, n) => Kind::Array(hide_result(store, t, f, args, out, somes), n),
        Kind::Slice(t) => Kind::Slice(hide_result(store, t, f, args, out, somes)),
        _ => return ty,
    };
    store.mk(kind)
}

/// The binders' tokens of the `Some` types written in `n`, in order,
/// those inside another trait value type left out.
pub(crate) fn written_some_binders(reader: &Reader<'_>, file: FileId, n: Node<'_>) -> Vec<u32> {
    let tree = reader.tree(file);
    let mut out = Vec::new();
    let mut i = n.index();
    while i < n.end_index() {
        let at = tree.node(i);
        if is_some_type(reader, file, at) {
            out.extend(some_binder_tokens(at));
            i = at.end_index();
        } else if at.kind() == K::FnType
            || at.kind() == K::PathType
                && last_args(at).is_some_and(|a| a.children().any(|c| c.kind() == K::ClosureType))
                && matches!(
                    last_segment(at).and_then(|t| reader.def(file, t.index())),
                    Some(Def::Builtin(b)) if (BUILTIN[b as usize].0, BUILTIN[b as usize].1)
                        == proverb_resolve::names::ANY
                )
        {
            i = at.end_index();
        } else {
            i += 1;
        }
    }
    out
}

/// Whether the binder at `(depth, i)` occurs in `ty` outside a projection,
/// whether inside one, and whether `ty` has a part this stage does not know
/// (`gen.any.type`).
fn occurrences(store: &impl Store, ty: Ty, depth: u32, i: u32) -> (bool, bool, bool) {
    let mut found = (false, false, false);
    occurs(store, ty, depth, i, false, &mut found);
    found
}

fn occurs(
    store: &impl Store,
    ty: Ty,
    depth: u32,
    i: u32,
    inside: bool,
    found: &mut (bool, bool, bool),
) {
    let list = |l: List, depth: u32, inside: bool, found: &mut (bool, bool, bool)| {
        for k in 0..store.len(l) {
            occurs(store, store.at(l, k), depth, i, inside, found);
        }
    };
    match store.kind(ty) {
        Kind::BoundVar(d, j) if d == depth && j == i => {
            if inside {
                found.1 = true;
            } else {
                found.0 = true;
            }
        }
        Kind::Tuple(l)
        | Kind::Adt(_, l)
        | Kind::Std(_, l)
        | Kind::Trait(_, l)
        | Kind::Opaque(_, _, l)
        | Kind::Hidden(l, _) => list(l, depth, inside, found),
        Kind::Associated(_, _, l) => list(l, depth, true, found),
        Kind::Array(t, _) | Kind::Slice(t) | Kind::HiddenValue(t) | Kind::Lent(t, _) => {
            occurs(store, t, depth, i, inside, found)
        }
        Kind::Arrow(a, b) | Kind::Equal(a, b) => {
            occurs(store, a, depth, i, inside, found);
            occurs(store, b, depth, i, inside, found);
        }
        Kind::FnPtr(l, r, _) => {
            list(l, depth, inside, found);
            occurs(store, r, depth, i, inside, found);
        }
        Kind::Any(l, body) | Kind::Some(l, body) => {
            list(l, depth + 1, inside, found);
            occurs(store, body, depth + 1, i, inside, found);
        }
        Kind::Unknown | Kind::Error => found.2 = true,
        _ => {}
    }
}

/// `ty` with each binder that is free in it moved `by` trait value types
/// further out, for a use inside `by` more of them. `cutoff` counts the
/// trait value types entered inside `ty`.
pub(crate) fn shift(store: &mut impl Store, ty: Ty, by: u32, cutoff: u32) -> Ty {
    if by == 0 {
        return ty;
    }
    fn list(store: &mut impl Store, l: List, by: u32, cutoff: u32) -> List {
        let parts: Vec<Ty> = (0..store.len(l))
            .map(|k| {
                let t = store.at(l, k);
                shift(store, t, by, cutoff)
            })
            .collect();
        store.mk_list(&parts)
    }
    let kind = match store.kind(ty) {
        Kind::BoundVar(d, i) if d >= cutoff => Kind::BoundVar(d + by, i),
        Kind::Tuple(l) => Kind::Tuple(list(store, l, by, cutoff)),
        Kind::Adt(id, l) => Kind::Adt(id, list(store, l, by, cutoff)),
        Kind::Std(s, l) => Kind::Std(s, list(store, l, by, cutoff)),
        Kind::Associated(id, m, l) => Kind::Associated(id, m, list(store, l, by, cutoff)),
        Kind::Trait(id, l) => Kind::Trait(id, list(store, l, by, cutoff)),
        Kind::Hidden(l, flags) => Kind::Hidden(list(store, l, by, cutoff), flags),
        Kind::Array(t, n) => Kind::Array(shift(store, t, by, cutoff), n),
        Kind::Slice(t) => Kind::Slice(shift(store, t, by, cutoff)),
        Kind::HiddenValue(t) => Kind::HiddenValue(shift(store, t, by, cutoff)),
        Kind::Lent(t, m) => Kind::Lent(shift(store, t, by, cutoff), m),
        Kind::FnPtr(l, r, ext) => {
            Kind::FnPtr(list(store, l, by, cutoff), shift(store, r, by, cutoff), ext)
        }
        Kind::Arrow(a, b) => Kind::Arrow(shift(store, a, by, cutoff), shift(store, b, by, cutoff)),
        Kind::Equal(a, b) => Kind::Equal(shift(store, a, by, cutoff), shift(store, b, by, cutoff)),
        Kind::Any(l, b) => Kind::Any(
            list(store, l, by, cutoff + 1),
            shift(store, b, by, cutoff + 1),
        ),
        Kind::Some(l, b) => Kind::Some(
            list(store, l, by, cutoff + 1),
            shift(store, b, by, cutoff + 1),
        ),
        Kind::Opaque(f, k, l) => Kind::Opaque(f, k, list(store, l, by, cutoff)),
        _ => return ty,
    };
    store.mk(kind)
}

/// `ty`, a part of a trait value type, with that type's binders replaced
/// by `witnesses`: `depth` counts the trait value types entered inside
/// it, and each binder of a type further out moves in by one.
pub(crate) fn instantiate(store: &mut impl Store, ty: Ty, witnesses: &[Ty], depth: u32) -> Ty {
    fn list(store: &mut impl Store, l: List, witnesses: &[Ty], depth: u32) -> List {
        let parts: Vec<Ty> = (0..store.len(l))
            .map(|k| {
                let t = store.at(l, k);
                instantiate(store, t, witnesses, depth)
            })
            .collect();
        store.mk_list(&parts)
    }
    let kind = match store.kind(ty) {
        Kind::BoundVar(d, i) if d == depth => {
            return match witnesses.get(i as usize) {
                Some(&w) => shift(store, w, depth, 0),
                None => store.mk(Kind::Error),
            };
        }
        Kind::BoundVar(d, i) if d > depth => Kind::BoundVar(d - 1, i),
        Kind::Tuple(l) => Kind::Tuple(list(store, l, witnesses, depth)),
        Kind::Adt(id, l) => Kind::Adt(id, list(store, l, witnesses, depth)),
        Kind::Std(s, l) => Kind::Std(s, list(store, l, witnesses, depth)),
        Kind::Associated(id, m, l) => Kind::Associated(id, m, list(store, l, witnesses, depth)),
        Kind::Trait(id, l) => Kind::Trait(id, list(store, l, witnesses, depth)),
        Kind::Hidden(l, flags) => Kind::Hidden(list(store, l, witnesses, depth), flags),
        Kind::Array(t, n) => Kind::Array(instantiate(store, t, witnesses, depth), n),
        Kind::Slice(t) => Kind::Slice(instantiate(store, t, witnesses, depth)),
        Kind::HiddenValue(t) => Kind::HiddenValue(instantiate(store, t, witnesses, depth)),
        Kind::Lent(t, m) => Kind::Lent(instantiate(store, t, witnesses, depth), m),
        Kind::FnPtr(l, r, ext) => Kind::FnPtr(
            list(store, l, witnesses, depth),
            instantiate(store, r, witnesses, depth),
            ext,
        ),
        Kind::Arrow(a, b) => Kind::Arrow(
            instantiate(store, a, witnesses, depth),
            instantiate(store, b, witnesses, depth),
        ),
        Kind::Equal(a, b) => Kind::Equal(
            instantiate(store, a, witnesses, depth),
            instantiate(store, b, witnesses, depth),
        ),
        Kind::Any(l, b) => Kind::Any(
            list(store, l, witnesses, depth + 1),
            instantiate(store, b, witnesses, depth + 1),
        ),
        Kind::Some(l, b) => Kind::Some(
            list(store, l, witnesses, depth + 1),
            instantiate(store, b, witnesses, depth + 1),
        ),
        Kind::Opaque(f, k, l) => Kind::Opaque(f, k, list(store, l, witnesses, depth)),
        _ => return ty,
    };
    store.mk(kind)
}

/// The code types (`macro.fn`): the declarations of `std::macros` that
/// stand for code, by their language items.
pub(crate) fn code_types(world: &proverb_resolve::World) -> Vec<ItemId> {
    let mut out: Vec<ItemId> = world
        .lang
        .iter()
        .filter(|(name, _)| name.starts_with("macros."))
        .map(|(_, id)| *id)
        .collect();
    out.sort_unstable_by_key(|id| id.0);
    out
}

/// Whether `ty` mentions a code type anywhere in it.
pub(crate) fn mentions_code(interner: &crate::ty::Interner, code: &[ItemId], ty: Ty) -> bool {
    let any = |l| {
        interner
            .global_list(l)
            .iter()
            .any(|t| mentions_code(interner, code, *t))
    };
    match interner.global_kind(ty) {
        Kind::Adt(id, args) => code.contains(&id) || any(args),
        Kind::Tuple(l) | Kind::Std(_, l) | Kind::Associated(_, _, l) | Kind::Trait(_, l) => any(l),
        Kind::Hidden(l, _) => any(l),
        Kind::Array(t, _) | Kind::Slice(t) | Kind::HiddenValue(t) | Kind::Lent(t, _) => {
            mentions_code(interner, code, t)
        }
        Kind::Arrow(a, b) | Kind::Equal(a, b) => {
            mentions_code(interner, code, a) || mentions_code(interner, code, b)
        }
        Kind::Any(l, t) | Kind::FnPtr(l, t, _) => any(l) || mentions_code(interner, code, t),
        _ => false,
    }
}
