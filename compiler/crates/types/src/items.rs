//! The signatures of the program's declarations, as types.
//!
//! Built once, before any body is checked, from the syntax trees and what
//! name resolution found; then only read.

use crate::codes;
use crate::count::NoCount;
use crate::replay::{Reuse, Revisions, SourceCache};
use crate::revise::{Pending, ReportReads};
use crate::ty::{
    FastMap, HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOCAL, HIDDEN_LOGICAL, IntTy, Interner, Kind, List,
    Std, Store, Ty,
};
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{
    Def, FileId, ItemId, ItemKind, LocalKind, ModuleId, PackageId, Resolved, Vis,
};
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
    /// `T: ?Send`: its values may have to stay on one thread
    /// (`types.class.send`)
    #[serde(default)]
    pub maybe_local: bool,
    /// `T: Copy`
    pub copy: bool,
    /// `T: Logical`: its snapshot is itself (`types.logical.snapshot`)
    #[serde(default)]
    pub logical: bool,
    /// `T: Literal` (`types.class.literal`)
    #[serde(default)]
    pub literal: bool,
    pub bound_nodes: Vec<u32>,
    /// The default written after `=` (`gen.param.default`), a node of the
    /// declaring file.
    #[serde(default)]
    pub default: Option<u32>,
    /// A function parameter named in `needs` or `gives`. Its argument must
    /// be known before looking up an entry (`fn.contract.determined`).
    #[serde(default)]
    pub in_contract: bool,
    /// `T: Closed`: its argument mentions no open name (`gen.any.closed`)
    #[serde(default)]
    pub closed: bool,
    /// `const N: usize`: its arguments are numbers this stage works out
    /// (`types.arg.const`)
    #[serde(default)]
    pub counts: bool,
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
    /// It stands for the forms with no name of their own.
    #[serde(default)]
    pub unlisted: bool,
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
    /// declared in an `import` block with at most logical fields: an object
    /// that only foreign code makes (`foreign.object.foreign`)
    #[serde(default)]
    pub foreign_object: bool,
    /// A foreign object with no `trusted` claim, which stays on its thread
    /// (`foreign.thread.object`).
    pub tied: bool,
    pub item: ItemId,
    pub kind: AdtKind,
    /// declared `struct Name(T, ..);`, with fields `0`, `1`, ..
    pub tuple: bool,
    pub name: String,
    pub file: FileId,
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    /// Associated types fixed by the declaration's bounds (core.check.drop-def).
    #[serde(default)]
    pub equalities: Vec<Equality>,
    /// Parenthesized permission indices, separate from the type arguments.
    #[serde(default)]
    pub indices: Vec<LogicalIndex>,
    pub fields: Vec<FieldSig>,
    pub variants: Vec<VariantSig>,
    /// The const argument of `#[repr(align(n))]` (`layout.repr.align`).
    #[serde(default)]
    pub align: Option<Ty>,
    /// Fixed representation, with the site of the attribute in the spec
    /// when a declaration has a separate implementation.
    #[serde(default)]
    pub fixed_repr: Option<(FileId, Span, bool)>,
    pub tag: Option<IntTy>,
    pub tag_values: Vec<u64>,
    pub c_payload: bool,
    /// declared `: Copy`, `: !Discard`, `: Logical`
    pub copy: bool,
    pub not_discard: bool,
    pub logical: bool,
    /// declared `#[derive(Phantom)]`: no runtime representation
    /// (`types.class.phantom`)
    #[serde(default)]
    pub phantom: bool,
    /// May be constructed for an omitted contract entry.
    #[serde(default)]
    pub ambient: bool,
    /// `#[derive(Drop)]`: its implementation of `Drop` is worked out from its
    /// fields (`values.drop.derive`)
    #[serde(default)]
    pub derives_drop: bool,
    /// `foundation::perm::Merged` (`perm.merged`).
    #[serde(default)]
    pub merged: bool,
    /// declared `#[derive(Literal)]`: a constant may be of it
    /// (`types.class.literal`)
    #[serde(default)]
    pub literal: bool,
    /// where the class is written, or the name if it is not
    pub class_span: Span,
    /// The type of each logical parameter that is not an opaque key
    /// (`n: Nat`, `stake: C`), by position; `None` for the others
    /// (`types.param.index`).
    #[serde(default)]
    pub logical_tys: Vec<Option<Ty>>,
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

#[derive(
    Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, serde::Serialize, serde::Deserialize,
)]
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

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TraitApplication {
    pub interface: ItemId,
    pub receiver: Ty,
    pub arguments: Vec<Ty>,
}

impl TraitApplication {
    /// Instantiate a requirement in the declaring trait's parameter order.
    pub(crate) fn instantiate(&self, store: &mut impl Store, args: &[Ty]) -> Self {
        Self {
            interface: self.interface,
            receiver: store.subst(self.receiver, args),
            arguments: self
                .arguments
                .iter()
                .map(|&t| store.subst(t, args))
                .collect(),
        }
    }

    /// The same, with every type mapped; `None` if one does not map.
    pub(crate) fn map_types(&self, f: &mut impl FnMut(Ty) -> Option<Ty>) -> Option<Self> {
        Some(TraitApplication {
            interface: self.interface,
            receiver: f(self.receiver)?,
            arguments: self
                .arguments
                .iter()
                .map(|t| f(*t))
                .collect::<Option<_>>()?,
        })
    }

    /// A charter witness supplies the pure stake type for its receiver.
    /// The permission is the share carrying that stake (perm.deed).
    pub(crate) fn is_charter(&self, resolved: &Resolved) -> bool {
        self.arguments.is_empty() && resolved.world.is_lang(self.interface, "charter")
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct AssociatedSig {
    pub name: String,
    pub node: u32,
    pub token: u32,
    pub copy: bool,
    pub discard: bool,
    /// not declared `?Send` (`types.class.send`)
    pub send: bool,
    /// The declaration supplies an erased type in its checked logical witness.
    pub logical: bool,
    /// The member's own logical parameters, `type Bound<p: Prop>`.
    #[serde(default)]
    pub indices: Vec<LogicalIndex>,
    pub indexed: bool,
    pub bounds: Vec<TraitApplication>,
    pub value: Option<Ty>,
    /// `value` with each of its own logical parameters as itself
    /// (`LocalIndex` of the parameter's token) rather than left open:
    /// the trait solver's definition at those parameters.
    #[serde(default)]
    pub indexed_value: Option<Ty>,
}

/// A logical parameter of a permission record or associated type member.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct LogicalIndex {
    pub name: String,
    /// the token that declares it
    pub decl: u32,
    pub ty: Ty,
}

/// A declared proposition, `prop P<A>(p: T, ..) { Arm(x: U, ..) => { .. } }`
/// (`logic.prop.decl`), or an opaque permission, which has no arms.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct PropSig {
    pub generics: Vec<Generic>,
    pub bounds: Vec<TraitApplication>,
    pub equalities: Vec<Equality>,
    /// Its value parameters, in order.
    pub params: Vec<LogicalIndex>,
    /// `Prop`, the type of an arm's condition.
    pub result: Ty,
    /// Its ways to be proved, in order; `None` for one declared with `;`
    /// (`logic.prop.opaque`).
    pub arms: Option<Vec<ArmSig>>,
}

/// A way to prove a proposition, `Via(middle: State) => { .. }`.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ArmSig {
    pub name: String,
    pub span: Span,
    pub witnesses: Vec<LogicalIndex>,
    /// How many parts its condition has (`logic.prop.decl.parts`).
    pub parts: usize,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TraitSig {
    pub file: FileId,
    pub node: u32,
    /// `trait T: ?Send`: a type that stays on one thread may implement it
    /// (`types.class.send`)
    #[serde(default)]
    pub local: bool,
    pub generics: Vec<Generic>,
    /// Uses the same Self-then-trait parameter scope as member signatures.
    pub bounds: Vec<TraitApplication>,
    /// what the bounds' bindings fix, `T: Tr<N = U>`
    #[serde(default)]
    pub equalities: Vec<Equality>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
    /// what the bounds of its associated types fix, as
    /// `type Part: Source<Item = Self::Item>` (`gen.assoc`)
    #[serde(default)]
    pub associated_equalities: Vec<Equality>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct NeedSlot {
    pub label: Option<String>,
    pub span: Span,
    pub proof: bool,
    /// Index in FnSig::contract_tys. Absent for proof entries and for
    /// entries whose type could not be lowered by this stage.
    pub permission: Option<usize>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FnSig {
    /// Prefix supplied by a trait or impl. Only the remaining parameters
    /// can be written at a call of this function.
    pub inherited_generics: usize,
    /// Call interface, including named and positional proof slots.
    pub needs: Vec<NeedSlot>,
    pub name: String,
    pub file: FileId,
    /// the declaration in the file's tree
    pub node: u32,
    pub name_span: Span,
    pub vis: Vis,
    pub visibility_file: FileId,
    /// the generic parameters in scope: an `impl`'s, then the function's
    pub generics: Vec<Generic>,
    /// The type each logical parameter in `generics` is a value of, its
    /// first bound (`p: Prop`), in the same order; `None` for others.
    #[serde(default)]
    pub logical_tys: Vec<Option<Ty>>,
    /// `self`, `&self` or `&mut self`, and the share of `self`
    pub receiver: Option<(Mode, u32)>,
    /// The argument in an explicit `self: T` receiver. The method owner stays `Self`.
    pub written_receiver: Option<Ty>,
    pub params: Vec<ParamSig>,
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
    /// the mode of each component of a result that is a tuple of places
    /// (`fn.accessor.one`); `ret_mode` is `&mut` only when every component
    /// is. Empty for any other result.
    #[serde(default)]
    pub ret_places: Vec<Mode>,
    /// where the result type is written
    pub ret_span: Option<Span>,
    pub logic: bool,
    /// `#[attr(Erase)]`: the function's calls are removed from the
    /// compiled program (`fn.erase`, RFC 0080).
    #[serde(default)]
    pub erase: bool,
    /// `open logic fn` (`logic.fn.open`): proof search sees its body.
    #[serde(default)]
    pub open: bool,
    pub owner: Option<ImplId>,
    pub self_ty: Option<Ty>,
    pub trait_owner: Option<ItemId>,
    pub bounds: Vec<TraitApplication>,
    /// Class requirements on projections have no trait dictionary.
    #[serde(default)]
    pub projected_copy: Vec<Ty>,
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
    /// `#[decidable]`: calls of the function have a decider
    /// (`logic.decide.fn`).
    #[serde(default)]
    pub decidable: Option<Decidable>,
}

/// What the decider of a `#[decidable]` function is.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum Decidable {
    /// The compiler writes it from the function's body.
    Body,
    /// It is the one that the proof `p` of `#[decidable(p)]` states, where
    /// `p` names an item.
    By(Option<ItemId>),
}

// Each distinct projected receiver is one implicit type argument. The
// function binds that argument to the associated type on the original
// owner, so Core checks both the equality and every prerequisite.
pub(crate) fn projected(sigs: &Sigs, f: &FnSig) -> Vec<Ty> {
    let mut types = f.owner.map_or_else(Vec::new, |id| {
        impl_projected(sigs, &sigs.impls[id.0 as usize])
    });
    if !f.logic {
        let copy = f.projected_copy.iter().copied();
        with_owners(
            sigs,
            f.bounds.iter().map(|b| b.receiver).chain(copy),
            &mut types,
        );
    }
    types
}

/// The associated types an implementation's bounds are on, as `projected`
/// lists a function's: each function of the implementation takes them
/// before its own.
pub(crate) fn impl_projected(sigs: &Sigs, imp: &ImplSig) -> Vec<Ty> {
    let mut types = Vec::new();
    with_owners(sigs, imp.bounds.iter().map(|b| b.receiver), &mut types);
    types
}

/// Whether `ty` is `ModelOf<T>` for a type parameter `T`. No binding fixes
/// a parameter to it, since every type has a model: a bound on it stays a
/// `where` bound, whose witness is a proof parameter.
fn is_param_model(sigs: &Sigs, ty: Ty) -> bool {
    let Kind::Associated(id, _, args, _) = sigs.interner.global_kind(ty) else {
        return false;
    };
    let args = sigs.interner.global_list(args);
    sigs.model_trait == Some(id)
        && matches!(args, [t] if matches!(sigs.interner.global_kind(*t), Kind::Param(_)))
}

/// Add each associated type of `found` to `types`, each after the one it
/// is an associated type of, independently of the order of the predicates.
/// Callers and definitions use this same ordering.
fn with_owners(sigs: &Sigs, found: impl Iterator<Item = Ty>, types: &mut Vec<Ty>) {
    for t in found {
        let start = types.len();
        let mut part = t;
        while let Kind::Associated(_, _, args, _) = sigs.interner.global_kind(part) {
            if types.contains(&part) || is_param_model(sigs, part) {
                break;
            }
            types.push(part);
            let Some(&receiver) = sigs.interner.global_list(args).first() else {
                break;
            };
            part = receiver;
        }
        types[start..].reverse();
    }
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
    pub maybe_local: bool,
    pub logical: bool,
}

impl FnSig {
    /// The non-proof entries in `gives`, with their slot in the
    /// instantiated contract. Entry.position includes preceding proofs.
    pub(crate) fn permission_outputs(&self) -> impl Iterator<Item = (usize, &RecordEntry)> {
        let inputs = self.needs.iter().filter(|q| q.permission.is_some()).count();
        self.contract_tys.iter().enumerate().skip(inputs)
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct RecordEntry {
    pub position: usize,
    pub node: u32,
    pub mode: Mode,
    pub ty: Ty,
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
    /// Written arguments of a trait with const parameters. The declaration
    /// check needs their original positions even when the selection engine
    /// cannot represent the trait application yet (gen.impl.const).
    #[serde(default)]
    pub(crate) const_trait_arguments: Box<[(GenericKind, Ty)]>,
    /// The trait's logical arguments, in order (`impl<a: AllocId>
    /// Tagged<a> for Owned<a>`): selection and coherence ignore them
    /// (`gen.impl.coherence`), the typed tree carries them.
    #[serde(default)]
    pub interface_indices: Vec<Ty>,
    pub generics: Vec<Generic>,
    /// Each generic's type where it is a logical parameter that is not an
    /// opaque index (`impl<C, prior: Asset<C>> ..`), as for a function.
    #[serde(default)]
    pub logical_tys: Vec<Option<Ty>>,
    pub bounds: Vec<TraitApplication>,
    /// what the bounds' bindings fix, `T: Tr<N = U>`
    #[serde(default)]
    pub equalities: Vec<Equality>,
    pub methods: Vec<FnId>,
    pub associated: Vec<AssociatedSig>,
    /// Ordinary associated defaults in this implementation's parameter
    /// space. Derived after merging files, never given fake syntax nodes.
    #[serde(default)]
    pub inherited: Vec<(String, Ty)>,
    /// An implementation with no trait: its associated constants
    /// (`Type::NAME`).
    #[serde(default)]
    pub consts: Vec<ConstSig>,
    /// `impl<T> Tr for T`: the one implementation of a derived
    /// trait, for every type (`gen.impl.no-blanket`)
    #[serde(default)]
    pub universal: bool,
}

/// An associated constant (`items.impl.const`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ConstSig {
    pub name: String,
    /// its declaration
    pub node: u32,
    /// the type it is declared with
    pub ty: Ty,
    /// The constant as a function ([`constant_fn`]): one of a logical type,
    /// one whose value has parts, or one whose implementation has parameters,
    /// which a use instantiates.
    pub function: Option<FnId>,
}

impl TraitSig {
    /// Substitution of the receiver followed by the ordinary type
    /// arguments covers every parameter, without logical index holes.
    pub fn ordinary_parameters(&self) -> bool {
        self.generics
            .iter()
            .all(|p| p.kind == GenericKind::Type && p.opaque_index.is_none())
    }
}

impl ImplSig {
    /// Where it is declared.
    pub(crate) fn place(&self) -> (FileId, u32) {
        (self.file, self.node)
    }

    pub(crate) fn associated_value(&self, name: &str) -> Option<Ty> {
        if let Some(own) = self.associated.iter().find(|a| a.name == name) {
            return own.value;
        }
        self.inherited
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, t)| *t)
    }

    /// Its own function `name`; none where the trait's default stands.
    pub(crate) fn supplies(&self, sigs: &Sigs, name: &str) -> Option<FnId> {
        self.methods
            .iter()
            .copied()
            .find(|m| sigs.fns[m.0 as usize].name == name)
    }

    /// The value of associated member `name` at the index arguments
    /// `own` of a projection (`gen.assoc`): its own logical parameters
    /// replaced by them. With no index arguments, the value as declared.
    pub(crate) fn associated_value_at(
        &self,
        store: &mut impl Store,
        name: &str,
        own: &[Ty],
    ) -> Option<Ty> {
        if !own.is_empty()
            && let Some(a) = self.associated.iter().find(|a| a.name == name)
            && let Some(value) = a.indexed_value
        {
            let decls: Vec<u32> = a.indices.iter().map(|i| i.decl).collect();
            return Some(store.subst_own(value, &decls, own));
        }
        self.associated_value(name)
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

/// The implementations of one trait, in order, and those for each struct or
/// enum.
#[derive(Clone, Default)]
pub(crate) struct TraitImpls {
    all: Vec<ImplId>,
    of_data: FastMap<ItemId, Vec<ImplId>>,
    others: Vec<ImplId>,
}

/// Put an implementation into a list in the order of their numbers. Most
/// come in that order.
pub(crate) fn insert_impl(list: &mut Vec<ImplId>, id: ImplId) {
    let at = match list.last() {
        Some(last) if last.0 >= id.0 => list.partition_point(|other| other.0 < id.0),
        _ => list.len(),
    };
    list.insert(at, id);
}

impl TraitImpls {
    pub(crate) fn insert(&mut self, receiver: Kind, id: ImplId) {
        insert_impl(&mut self.all, id);
        insert_impl(self.list(receiver), id);
    }

    pub(crate) fn remove(&mut self, receiver: Kind, id: ImplId) {
        self.all.retain(|other| *other != id);
        self.list(receiver).retain(|other| *other != id);
    }

    fn list(&mut self, receiver: Kind) -> &mut Vec<ImplId> {
        match receiver {
            Kind::Adt(data, _) => self.of_data.entry(data).or_default(),
            _ => &mut self.others,
        }
    }

    /// Those that could be for a receiver of this kind. A trait can have an
    /// implementation for every type of the package, and all but a few are
    /// for some other struct or enum.
    pub(crate) fn for_receiver(&self, receiver: Kind) -> impl Iterator<Item = ImplId> + '_ {
        let (own, rest) = match receiver {
            Kind::Adt(data, _) => (
                self.of_data.get(&data).map_or(&[][..], Vec::as_slice),
                &self.others,
            ),
            // a type of a known form that is no struct or enum
            Kind::Int(_)
            | Kind::Float(_)
            | Kind::Bool
            | Kind::Char
            | Kind::Str
            | Kind::Never
            | Kind::Nat
            | Kind::LogicInt
            | Kind::Prop
            | Kind::Tuple(_)
            | Kind::Array(..)
            | Kind::Slice(_)
            | Kind::Std(..)
            | Kind::FnPtr(..) => (&[][..], &self.others),
            _ => (&[][..], &self.all),
        };
        own.iter().chain(rest).copied()
    }

    /// Those whose head could match this receiver as it stands
    /// (`founded::matches`). Only a head for the same struct or enum matches
    /// one, so for anything else, such as a type parameter of the body at
    /// hand, no implementation for a struct or enum is among them.
    pub(crate) fn matching(&self, receiver: Kind) -> impl Iterator<Item = ImplId> + '_ {
        let own = match receiver {
            Kind::Adt(data, _) => self.of_data.get(&data),
            _ => None,
        };
        own.into_iter().flatten().chain(&self.others).copied()
    }
}

impl std::ops::Deref for TraitImpls {
    type Target = [ImplId];
    fn deref(&self) -> &[ImplId] {
        &self.all
    }
}

/// A public declaration and, for concrete trait selection, its implementation.
pub type SelectedMethod = (FnId, Option<ImplId>);

/// Clients inherit the library's overloads. A local trait implementation
/// extends only the affected receiver, preserving candidate order.
type PrimitiveMethods = std::sync::Arc<FastMap<String, Vec<SelectedMethod>>>;

#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct Sigs {
    /// Fixed templates in function order. Rebuild while assigning the
    /// merged function numbers, including on a file-shard hit.
    #[serde(skip)]
    pub(crate) macro_fns: Vec<usize>,
    /// The derive index is rebuilt after merging signature shards.
    #[serde(skip)]
    pub(crate) declaring_templates: bool,
    /// Resolved, checked producers survive the frozen library prefix. File
    /// shards never own this index. Build it after merging the signatures.
    #[serde(skip)]
    pub(crate) registered_derives: FastMap<ItemId, Registered>,
    /// Closed typed guest from the checked library. A client only pays
    /// for preparing this program when it requests a computed derive.
    #[serde(skip)]
    pub(crate) library_producers: Option<crate::templates::Library>,
    /// The library checked these jobs while making its private program.
    /// Their signatures still occupy slots, but they have no runtime body.
    #[serde(skip)]
    pub(crate) library_templates: std::sync::Arc<[usize]>,
    // Derived only in the completed signature world. Never transfer
    // unreconciled type IDs in a shard, package image or cache entry.
    #[serde(skip)]
    pub(crate) closed_functions: Option<std::sync::Arc<closed_functions::Functions>>,
    /// All methods added during the declaring pass, numbered after
    /// written signatures and before default inheritance.
    #[serde(skip)]
    pub(crate) declaring_methods: std::ops::Range<u32>,
    #[serde(skip)]
    pub(crate) generated: Option<std::sync::Arc<generated::Generated>>,
    /// Signature for checking the function as code. Fixed macros still
    /// use their index signature. A body edit can switch representations
    /// without changing the signature table.
    #[serde(skip)]
    pub(crate) macro_code: std::collections::BTreeMap<(u32, u32), crate::templates::Code>,
    #[serde(skip)]
    pub(crate) code_helpers: std::collections::BTreeSet<ItemId>,
    #[serde(skip)]
    pub(crate) solver: crate::queries::Catalog,
    /// Which parameters each run-time struct and enum holds inline
    /// (`types.decl.finite`), for the bodies' trait value types
    /// (`gen.any.layout`).
    #[serde(skip)]
    pub(crate) held_inline: crate::finite::HeldInline,
    /// What each struct, enum and union reaches (`types.class.send`).
    #[serde(skip)]
    pub(crate) reached: crate::send::Table,
    /// The type each opaque type of a function's `Some` result hides, at
    /// the function's own parameters, once its body is checked
    /// (`gen.some.result`), by function.
    #[serde(skip)]
    pub(crate) hidden: FastMap<FnId, Vec<Ty>>,
    /// Source reads that determined a result's representation. Library
    /// representations are covered by the prefix identity.
    #[serde(skip)]
    pub(crate) hidden_reads: FastMap<FnId, Vec<crate::record::Dep>>,
    /// How many files, from the first, the passes over every declaration
    /// have been through already: a prefix's (`TypesPrefix`). What those
    /// passes find of a declaration there reads only declarations there.
    #[serde(skip)]
    pub(crate) done_files: u32,
    /// Function boundary paired with done_files. Keep this independent
    /// of physical sharing, which can change after a mutable access.
    #[serde(skip)]
    pub(crate) done_fns: usize,
    /// Like done_fns, count frozen rows. An implementation added later
    /// can have the source file of a library template.
    #[serde(skip)]
    pub(crate) done_impls: usize,
    /// The declarations that those passes still have to go through, in a
    /// live session that changes only these.
    #[serde(skip)]
    pub(crate) pending: Option<Pending>,
    /// What the reports on declarations read, in a live session.
    #[serde(skip)]
    pub(crate) report_reads: ReportReads,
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
    /// `Typed` (`logic.typeid`), decided from a type's structure.
    pub typed_trait: Option<ItemId>,
    /// `OneThread` (language item `one_thread`): what reaches it has no
    /// `Send` (`types.class.send`)
    #[serde(default)]
    pub one_thread: Option<ItemId>,
    /// std's `List` (lang item `list`): the model of array and slice
    /// contents
    #[serde(skip)]
    pub list_adt: Option<ItemId>,
    /// std's `Foreign` (lang item `foreign`): the right to one foreign object
    /// (`foreign.own`)
    #[serde(skip)]
    pub foreign_adt: Option<ItemId>,
    /// std's `Box` (lang item `box`), which foreign code holds as one pointer
    /// (`foreign.own.cross`)
    #[serde(skip)]
    pub box_adt: Option<ItemId>,
    /// std's `Drop` (lang item `drop`): what runs when a value goes out
    /// of scope (`values.drop`)
    #[serde(skip)]
    pub drop_trait: Option<ItemId>,
    /// std's `unreachable(p: @False) -> !` (lang item `unreachable`), the
    /// one run-time function logical code may call
    /// (`logic.unreachable.logic`)
    #[serde(skip)]
    pub unreachable: Option<ItemId>,
    pub adts: crate::record::ItemTable<AdtSig>,
    /// Those of `adts` that are declared `extern`.
    pub(crate) foreign_adts: std::collections::BTreeSet<ItemId>,
    pub fns: crate::function_table::Functions,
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
    /// declared propositions (`logic.prop.decl`) and opaque permissions,
    /// `perm Alive(k: Lifetime);`
    #[serde(default)]
    pub props: crate::record::ItemTable<PropSig>,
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
    pub(crate) impls_of_trait: crate::record::Map<crate::record::TraitImplsKey, TraitImpls>,
    #[serde(skip)]
    pub(crate) blanket_by_name: FastMap<u32, Vec<ImplId>>,
    #[serde(skip)]
    pub primitive_methods: crate::record::Map<crate::record::StdKey, PrimitiveMethods>,
    /// The methods of the derived traits, which every type has, by name:
    /// the one implementation's function of each (`gen.impl.no-blanket`),
    /// which a call names directly, as there is nothing to select.
    #[serde(skip)]
    pub(crate) universal_methods: FastMap<String, Vec<FnId>>,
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

/// The type of a `static mut`'s name, `StaticMut` (`static.mut.handle`).
const STATIC_MUT: &str = "mem.static_mut";

impl Sigs {
    /// Both declaring and expression macros use the same checked
    /// implementations in std. An operator may join only like lists.
    pub(crate) fn fragment_operator(
        &self,
        reader: &Reader<'_>,
        id: ItemId,
        interface: &str,
        name: &str,
    ) -> Option<(FnId, ImplId)> {
        let tr = reader.std().std_item("ops", interface)?;
        let mut found = self
            .adt_methods
            .get(&id)?
            .get(name)?
            .iter()
            .filter(|(owner, _)| {
                let imp = &self.impls[owner.0 as usize];
                matches!(imp.interface, Some((Def::Item(t), _)) if t == tr)
                    && reader.std().in_std(reader.module(imp.file))
                    && matches!(imp.interface_args.as_deref(), Some([arg]) if *arg == imp.self_ty)
            });
        let &(_, (member, Some(owner))) = found.next()? else {
            return None;
        };
        found.next().is_none().then_some((member, owner))
    }

    pub(crate) fn declaring_helpers(&self) -> &[crate::declaring_calls::Target] {
        self.closed_functions
            .as_ref()
            .map_or(&[], |table| &table.helpers)
    }

    pub(crate) fn placed_function(
        &self,
        reader: &Reader<'_>,
        id: FnId,
    ) -> Option<crate::check::FnResult> {
        self.closed_functions
            .as_ref()?
            .place(reader, &self.fns[id.0 as usize])
    }

    /// A lowered use depends on the defining body as well as its header.
    pub(crate) fn hidden_type(&self, f: FnId, k: u32) -> Option<Ty> {
        if let Some(deps) = self.hidden_reads.get(&f) {
            for &dep in deps {
                crate::record::record(dep);
            }
        }
        self.hidden.get(&f)?.get(k as usize).copied()
    }

    /// Whether a type of this kind is a `Merged` (`perm.merged`).
    pub(crate) fn merged(&self, kind: Kind) -> bool {
        matches!(kind, Kind::Adt(id, _) if self.adts.get(&id).is_some_and(|adt| adt.merged))
    }

    /// These signatures with their types numbered in the order the
    /// declarations name them, and what numbers the types of a body, made
    /// here or in the body's own arena, after those. How types are numbered depends on when each was made,
    /// which differs between a program collected with the library and one
    /// collected after it, so tests that compare the two renumber both.
    #[doc(hidden)]
    pub fn renumbered(&self) -> (Sigs, impl FnMut(&Interner, &[Ty]) -> Vec<Ty>) {
        let mut out = self.clone();
        let from = self.interner.clone();
        let in_order = |ids: &mut dyn Iterator<Item = &ItemId>| {
            let mut ids: Vec<ItemId> = ids.copied().collect();
            ids.sort_by_key(|id| id.0);
            ids
        };
        let mut into = Interner::default();
        let mut memo = FastMap::default();
        let mut mv = |t: Ty| into.import(&from, t, &mut memo);
        for id in in_order(&mut self.adts.keys()) {
            if let Some(adt) = out.adts.get_mut(&id) {
                adt.map_types(&mut mv);
            }
        }
        for i in 0..self.fns.len() {
            if let Some(f) = out.fns.get_mut(i) {
                f.map_types(&mut mv);
            }
        }
        for i in 0..self.impls.len() {
            if let Some(imp) = out.impls.get_mut(i) {
                imp.map_types(&mut mv);
            }
        }
        for id in in_order(&mut self.traits.keys()) {
            if let Some(tr) = out.traits.get_mut(&id) {
                tr.map_types(&mut mv);
            }
        }
        for id in in_order(&mut self.values.keys()) {
            if let Some(t) = out.values.get_mut(&id) {
                *t = mv(*t);
            }
        }
        for id in in_order(&mut self.props.keys()) {
            if let Some(prop) = out.props.get_mut(&id) {
                prop.map_types(&mut mv);
            }
        }
        for &(t, file, node) in &from.written {
            let t = into.import(&from, t, &mut memo);
            Store::written(&mut into, t, file, node);
        }
        out.interner = into.clone();
        let of_body = move |local: &Interner, types: &[Ty]| {
            let (global, mut memo) = (&from, FastMap::default());
            let from = crate::ty::View { global, local };
            let mut mv = |t: &Ty| crate::ty::import_type(&mut into, from, *t, &mut memo);
            types.iter().map(&mut mv).collect()
        };
        (out, of_body)
    }

    /// The default of a type parameter that a declaration of `file` lists.
    /// Only one that is written is a read of that declaration.
    pub(crate) fn default_of(&self, file: FileId, parameter: &Generic) -> Option<Ty> {
        parameter.default?;
        self.defaults.get(&(file, parameter.decl)).copied()
    }

    /// The implementations of a trait, in order.
    pub fn implementations(&self, of: ItemId) -> &[ImplId] {
        self.impls_of_trait.get(&of).map_or(&[], |all| all)
    }

    /// The method `name` of a derived trait, which every type has.
    pub(crate) fn universal_candidates(&self, name: &str) -> &[FnId] {
        crate::record::record(crate::record::Dep::Derived(5));
        self.universal_methods.get(name).map_or(&[], Vec::as_slice)
    }
    pub(crate) fn universal_methods(&self) -> impl Iterator<Item = (&str, FnId)> {
        self.universal_methods
            .iter()
            .flat_map(|(name, ids)| ids.iter().map(move |&id| (name.as_str(), id)))
    }

    /// The type that the constant or static `id` is declared with, which is
    /// its value's. The name of a `static mut` has another one, in `values`.
    pub(crate) fn declared(&self, reader: &Reader<'_>, id: ItemId) -> Option<Ty> {
        let ty = *self.values.get(&id)?;
        let item = reader.item(id);
        let mutable = item.kind == ItemKind::Static
            && reader.node(item.file, item.node).child(K::Mut).is_some();
        match self.interner.kind(ty) {
            Kind::Adt(handle, args) if mutable && reader.std().is_lang(handle, STATIC_MUT) => {
                Some(self.interner.at(args, 0))
            }
            _ => Some(ty),
        }
    }
    /// Whether every type meets the trait `id`, asking nothing of an
    /// implementation: only Model (types.logical.model).
    pub fn met_by_every(&self, id: ItemId) -> bool {
        Some(id) == self.model_trait
    }

    /// `Typed` by a type's structure (`logic.typeid`): `None` when `ty`
    /// has no key, else the type parameters and associated types it is
    /// made of, which must have keys of their own. A type with a logical
    /// index, a function pointer or a trait value has none.
    pub fn typed_parts(&self, store: &impl crate::ty::Store, ty: Ty) -> Option<Vec<Ty>> {
        use crate::ty::Kind;
        let mut out = vec![];
        let mut todo = vec![ty];
        while let Some(t) = todo.pop() {
            match store.kind(t) {
                Kind::Int(_)
                | Kind::Float(_)
                | Kind::Bool
                | Kind::Char
                | Kind::Str
                | Kind::Never => {}
                Kind::Unknown | Kind::Error | Kind::Numeral(_) => {}
                Kind::Param(_) | Kind::Associated(..) => out.push(t),
                Kind::Tuple(l) | Kind::Std(crate::ty::Std::Ptr | crate::ty::Std::Static, l) => {
                    todo.extend((0..store.len(l)).map(|i| store.at(l, i)))
                }
                // the key says the length, which a const parameter's
                // value is not known here to have
                Kind::Array(e, n) if store.kind(n).number().is_some() => todo.push(e),
                Kind::Slice(e) => todo.push(e),
                Kind::Adt(id, l) => {
                    let a = self.adts.get(&id)?;
                    let logical = |g: &Generic| g.kind == GenericKind::Logical;
                    if !a.indices.is_empty()
                        || a.generics.iter().any(logical)
                        || store.len(l) != a.generics.len()
                    {
                        return None;
                    }
                    todo.extend((0..store.len(l)).map(|i| store.at(l, i)));
                }
                _ => return None,
            }
        }
        Some(out)
    }
}

impl Sigs {
    pub(crate) fn insert_adt(&mut self, id: ItemId, adt: AdtSig) {
        if adt.foreign {
            self.foreign_adts.insert(id);
        } else {
            self.foreign_adts.remove(&id);
        }
        self.adts.insert(id, adt);
    }

    /// Save only the columns of a portable file shard. In particular,
    /// never pin the revision's short-head index or derived lookup tables.
    pub(crate) fn for_replay(&self) -> Self {
        Self {
            self_requiring_traits: self.self_requiring_traits.clone(),
            target: self.target,
            interner: self.interner.for_replay(),
            adts: self.adts.clone(),
            foreign_adts: self.foreign_adts.clone(),
            fns: self.fns.clone(),
            traits: self.traits.clone(),
            fn_of_item: self.fn_of_item.clone(),
            local_fns: self.local_fns.clone(),
            impls: self.impls.clone(),
            values: self.values.clone(),
            props: self.props.clone(),
            interface_fns: self.interface_fns.clone(),
            ..Self::default()
        }
    }

    /// `unreachable(p)` is the only runtime call with a logical result
    /// (`logic.unreachable.logic`). Identify it by its language item.
    pub(crate) fn is_unreachable(&self, fid: FnId) -> bool {
        self.unreachable.and_then(|id| self.fn_of_item.get(&id)) == Some(&fid)
    }

    /// A type's implementation of std's `Drop`, if it has one.
    pub(crate) fn drop_impl(&self, item: ItemId) -> Option<&ImplSig> {
        let drop = self.drop_trait?;
        self.impls_of
            .get(&item)
            .into_iter()
            .flatten()
            .map(|i| &self.impls[i.0 as usize])
            .find(|imp| matches!(imp.interface, Some((Def::Item(id), _)) if id == drop))
    }

    /// Whether a value of this kind is a logical value (`types.logical`):
    /// a logical primitive, a model `ModelOf<T>` (the `Model` trait's
    /// projection) or a logical struct or enum. A field of such a type
    /// holds nothing at run time.
    pub fn logical_value(&self, kind: Kind) -> bool {
        match kind {
            k if k.logical() => true,
            Kind::Associated(tr, ..) => Some(tr) == self.model_trait,
            Kind::Adt(id, _) => self.adts.get(&id).is_some_and(|d| d.logical),
            _ => false,
        }
    }

    /// Only the suffix still needs declaration diagnostics.
    pub(crate) fn pending_functions(&self) -> impl Iterator<Item = &FnSig> {
        self.pending_ids().into_iter().map(|i| &self.fns[i])
    }

    /// The numbers of those functions.
    pub(crate) fn pending_ids(&self) -> Vec<usize> {
        match &self.pending {
            Some(pending) => pending.fns.clone(),
            None => {
                let from = self.done_fns..self.fns.len();
                from.filter(|&i| self.fns.lives(i)).collect()
            }
        }
    }

    /// The numbers of the implementations that the passes still have to go
    /// through.
    pub(crate) fn pending_impls(&self) -> Vec<usize> {
        match &self.pending {
            Some(pending) => pending.impls.clone(),
            None => (self.done_impls..self.impls.unrecorded().len()).collect(),
        }
    }

    /// The structs, enums and unions that they still have to go through, in
    /// order.
    pub(crate) fn pending_adts(&self) -> Vec<ItemId> {
        let mut ids: Vec<_> = match &self.pending {
            Some(pending) => pending.adts.clone(),
            None => {
                let adts = self.adts.unrecorded().iter();
                let todo = adts.filter(|(_, a)| !self.done(a.file));
                todo.map(|(id, _)| *id).collect()
            }
        };
        ids.sort_unstable_by_key(|id| id.0);
        ids
    }

    /// The traits that they still have to go through, in order.
    pub(crate) fn pending_traits(&self) -> Vec<ItemId> {
        let mut ids: Vec<_> = match &self.pending {
            Some(pending) => pending.traits.clone(),
            None => {
                let traits = self.traits.unrecorded().iter();
                let todo = traits.filter(|(_, t)| !self.done(t.file));
                todo.map(|(id, _)| *id).collect()
            }
        };
        ids.sort_unstable_by_key(|id| id.0);
        ids
    }

    /// Whether the passes over every declaration have been through `file`,
    /// so that what they find there was found then. A live session tells
    /// this of each declaration ([`Pending`]) and takes no finding.
    pub(crate) fn done(&self, file: FileId) -> bool {
        self.pending.is_none() && file.0 < self.done_files
    }

    /// The current share record schema binds only Charter models and witnesses.
    pub fn charter_layout_models(&self, resolved: &Resolved, adt: &AdtSig) -> bool {
        let mut parameters = std::collections::HashSet::new();
        for bound in &adt.bounds {
            let Kind::Param(parameter) = self.interner.global_kind(bound.receiver) else {
                return false;
            };
            if !bound.is_charter(resolved) || parameter as usize >= adt.generics.len() {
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

    /// A module output can have the same declaration text as a written
    /// item. The item's content revision includes this distinction.
    pub(crate) fn module_output(&self, id: ItemId) -> bool {
        let item = self.item(id);
        self.resolved.world.module_output(item.file, item.name_span)
    }

    /// What is known of the standard library: its language items, the
    /// prelude and which modules are std's.
    pub fn std(&self) -> &'r proverb_resolve::World {
        crate::record::record(crate::record::Dep::Std);
        &self.resolved.world
    }

    /// Source-level categories for the generic fragment representation.
    /// Match the alias before type lowering discards its identity.
    pub(crate) fn fragment_alias(&self, id: ItemId) -> bool {
        let item = self.item(id);
        if item.kind != ItemKind::Type {
            return false;
        }
        proverb_resolve::package::fragment_alias_tag(&item.name)
            .is_some_and(|tag| self.std().is_lang(id, tag))
    }

    /// Public descriptors available to a declaring macro. User types
    /// with the same spelling are ordinary runtime types.
    pub(crate) fn fragment_entry(&self, id: ItemId, name: &str) -> bool {
        let tag = match name {
            "Field" => "macros.field",
            "Attrs" => "macros.attrs",
            "FieldOf" => "macros.field_of",
            "Variant" => "macros.variant",
            "Trait" => "macros.trait",
            "VariantBinding" => "macros.binding",
            "VariantPattern" => "macros.pattern",
            "VariantPayload" => "macros.payload",
            "Fn" => "macros.fn",
            "Param" => "macros.param",
            "Generic" => "macros.generic",
            "Init" => "macros.init",
            "Arm" => "macros.arm",
            "Elem" => "macros.elem",
            "Arg" => "macros.arg",
            "Bound" => "macros.bound",
            _ => return false,
        };
        self.std().is_lang(id, tag)
    }

    /// The module of a file. The organization of the packages fixes it: it
    /// records nothing.
    pub fn module(&self, file: FileId) -> ModuleId {
        self.resolved.world.file(file).module
    }

    /// The package of a file, which its module fixes.
    pub fn package(&self, file: FileId) -> PackageId {
        self.resolved.world.module(self.module(file)).package
    }

    /// Both the identity being tested (possibly a user declaration)
    /// and the standard library determine this answer.
    pub fn is_lang(&self, id: ItemId, name: &str) -> bool {
        crate::record::record(crate::record::Dep::Item(id));
        self.std().is_lang(id, name)
    }

    /// A structural model or a derive fully represented by generated
    /// impls. Neither imposes an extra class requirement on the data.
    pub fn represented_derive(
        &self,
        sigs: &Sigs,
        file: FileId,
        bound: Node<'_>,
        interface: ItemId,
    ) -> bool {
        crate::record::record(crate::record::Dep::At(file, bound.index()));
        (Some(interface) == sigs.model_trait && bound.child(K::DeriveArgs).is_none())
            || sigs.derived_bound(file, bound.index(), interface)
            || self
                .resolved
                .world
                .file(file)
                .expanded_derives
                .binary_search(&bound.index())
                .is_ok()
    }

    /// Whether a trait is in scope at a place of a file.
    pub fn trait_in_scope(&self, file: FileId, at: Span, id: ItemId) -> bool {
        // the block imports around `at` are in the body's own text
        crate::record::record(crate::record::Dep::Imports(file));
        crate::record::record(crate::record::Dep::Item(id));
        // life.lend provides the two place operations in every module.
        // This affects lookup only. Their bounds still require evidence.
        self.is_lang(id, "lend")
            || self.is_lang(id, "lend_mut")
            || self.resolved.trait_in_scope(file, at, id)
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
    pub fn text(&self, file: FileId) -> &'r proverb_syntax::SourceText {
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
        self.resolved.files[file.0 as usize].uses.def(tok)
    }
}

/// Recognize the logical width by the resolved primitive (ops.by.prop).
pub(crate) fn pointer_width_path<'a>(
    path: Node<'a>,
    text: &str,
    resolve: impl FnOnce(Node<'a>) -> Option<Def>,
) -> bool {
    let mut parts = path.children().filter(|c| c.kind() == K::PathSeg);
    let (Some(root), Some(member), None) = (parts.next(), parts.next(), parts.next()) else {
        return false;
    };
    member.text(text) == "BITS"
        && root.child(K::GenericArgs).is_none()
        && matches!(root.child(K::Ident).and_then(resolve), Some(Def::Builtin(i))
            if matches!(BUILTIN[i as usize].0, "usize" | "isize"))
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

mod closed_functions;
mod closed_templates;
mod declaring;

pub(crate) use declaring::{Registered, subject_initializer};
pub(crate) use declaring::{fragment_interface, quoted_interface, record_subject, subject_bounds};
pub(crate) mod generated;
pub(crate) mod members;
pub(crate) use closed_templates::{BoolPattern, closed as closed_type};
pub(crate) use declaring::selector_type;
pub use generated::{DeriveSites, ExportIdentities};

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

/// The name a term argument written in braces is, `{k}`: the block's one
/// expression, when it is a path.
fn braced_name(arg: Node<'_>) -> Option<Node<'_>> {
    if arg.kind() != K::Block {
        return None;
    }
    let mut parts = arg.children().filter(|c| !c.is_token());
    let only = parts.next()?;
    if parts.next().is_some() {
        return None;
    }
    let expr = match only.kind() {
        K::ExprStmt => only.children().find(|c| !c.is_token())?,
        _ => only,
    };
    (expr.kind() == K::PathExpr).then_some(expr)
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
    pub target: proverb_target::Target,
    pub interner: &'a mut S,
    pub file: FileId,
    pub generics: &'a [Generic],
    pub scoped_indices: Option<&'a FastMap<u32, Ty>>,
    /// In a function's signature, the declarations of its parameters
    /// lowered so far: one written as a logical type argument is
    /// `ValueParam` (`types.param.index`).
    pub value_params: Vec<u32>,
    /// In a body, any other local written as a logical type argument is
    /// `LocalTerm`.
    pub body_locals: bool,
    /// In a struct's field types, the declarations of its fields lowered
    /// so far: one written as a logical type argument is `FieldParam`.
    pub field_params: Vec<u32>,
    /// The tuple types being lowered, innermost last, each with the
    /// declarations of its components lowered so far (`u32::MAX` for one
    /// without a name); a function's named results are one. A component
    /// written as a logical type argument is `Component`
    /// (`types.tuple.dependent`).
    pub components: Vec<Vec<u32>>,
    /// The logical parameters of the associated type member whose value is
    /// being lowered (`type In<k: Lifetime> = Ref<k, u32>;`): an index
    /// argument naming one is left to elaboration, as index arguments of a
    /// projection are outside its identity.
    pub own_indices: Vec<u32>,
    /// Lower an argument naming one of `own_indices` as that parameter
    /// (`LocalIndex`), for the trait solver, which works an associated
    /// type out at its index terms (`gen.assoc`).
    pub keep_own_indices: bool,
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

/// Reject value-only results before projecting parameters to an expression
/// call signature. Otherwise valid helper parameters can cause cascades in
/// a body which cannot be used as a macro entry in the first place.
fn collect_non_expression_macro(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    file: FileId,
    decl: Node<'_>,
) -> bool {
    if let Some(ret) = decl.child(K::Ret).and_then(|r| r.only_child())
        && (macro_scalar(reader, file, ret).is_some()
            || matches!(last_segment(ret).and_then(|n| reader.def(file, n.index())),
                Some(Def::Item(id)) if reader.std().is_lang(id, "macros.name")))
    {
        let ty = ret.text(reader.text(file)).trim();
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::MACRO_UNSUPPORTED,
                format!("no use form takes a macro result of type {ty}"),
                ret.span(),
                "this is a value computed while building code",
            )
            .help("use an ordinary `fn` to return the value to a macro"),
        ));
        return true;
    }
    closed_templates::collect(reader, sigs, file, decl)
}

fn macro_scalar(reader: &Reader<'_>, file: FileId, node: Node<'_>) -> Option<Kind> {
    if last_args(node).is_some() {
        return None;
    }
    let name = last_segment(node)?;
    let Def::Builtin(i) = reader.def(file, name.index())? else {
        return None;
    };
    Some(match BUILTIN[i as usize].0 {
        "bool" => Kind::Bool,
        "char" => Kind::Char,
        name => Kind::Int(IntTy::from_name(name)?),
    })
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
        self.ty_at(n, None)
    }

    fn ty_at(&mut self, n: Node<'r>, signature: Option<u32>) -> Ty {
        let n = n.unparenthesized_type();
        match n.kind() {
            K::NeverType => self.mk(Kind::Never),
            K::MacroType => self.place_type(n),
            K::PathType => self.path_in(n, signature),
            K::QualifiedType => self.qualified_type(n),
            K::TupleType => {
                // each component's type sees the components before it
                // (`types.tuple.dependent`)
                self.components.push(Vec::new());
                let mut parts = Vec::new();
                for c in n.children().filter(|c| !c.is_token()) {
                    let (name, written) = match c.kind() {
                        K::Param => (
                            c.child(K::Ident).map_or(u32::MAX, |name| name.index()),
                            c.children().find(|t| is_type_node(t.kind())),
                        ),
                        _ => (u32::MAX, Some(c)),
                    };
                    parts.push(match written {
                        Some(t) => self.ty_at(t, signature),
                        None => self.unknown(),
                    });
                    if let Some(frame) = self.components.last_mut() {
                        frame.push(name);
                    }
                }
                self.components.pop();
                let l = self.interner.mk_list(&parts);
                self.mk(Kind::Tuple(l))
            }
            K::ArrayType => {
                let mut parts = n.children().filter(|c| !c.is_token());
                let elem = match parts.next() {
                    Some(c) => self.ty(c),
                    None => self.unknown(),
                };
                let len = match parts.next() {
                    Some(c) => self.const_argument(c),
                    None => self.unknown(),
                };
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
            // `fn(P1, .., Pn) -> R needs(..) gives(..)` (`fn.pointer`): a
            // parameter and an entry keep their mode; the result is a
            // value, `()` when it is not written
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
                        K::RefType if !after_arrow => {
                            let mutable = c.child(K::Mut).is_some();
                            let inner = match c.children().find(|x| is_type_node(x.kind())) {
                                Some(t) => self.ty(t),
                                None => self.unknown(),
                            };
                            params.push(self.mk(Kind::Lent(inner, mutable)));
                        }
                        k if is_type_node(k) && after_arrow => {
                            // `-> (r: u32)` is a `u32` with a name
                            let mut parts = c.children().filter(|p| !p.is_token());
                            let only = match (parts.next(), parts.next()) {
                                (Some(p), None) if p.kind() == K::Param => {
                                    p.children().find(|t| is_type_node(t.kind()))
                                }
                                _ => None,
                            };
                            result = Some(self.ty(only.unwrap_or(c)));
                        }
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
                for (clause, gives) in [(K::Needs, false), (K::Gives, true)] {
                    for entry in contract_entries(n, clause) {
                        let Some(written) = entry.children().find(|c| is_type_node(c.kind()))
                        else {
                            continue;
                        };
                        let (mode, inner) = mode_of(written);
                        let ty = match inner {
                            Some(inner) => self.ty(inner),
                            None => self.unknown(),
                        };
                        let ty = match mode {
                            Mode::Val => ty,
                            Mode::Shr => self.mk(Kind::Lent(ty, false)),
                            Mode::Mut => self.mk(Kind::Lent(ty, true)),
                        };
                        params.push(self.mk(Kind::Entry(ty, gives)));
                    }
                }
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
    fn any_type(&mut self, n: Node<'r>, carrier: Option<ItemId>) -> Ty {
        self.trait_value(n, false, carrier)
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
            // An alias is diagnosed at the declaration, once even if it
            // has multiple uses in other files.
            if !self.expanding.is_empty() {
                return self.mk(Kind::Error);
            }
            self.args(n);
            return self.error(misplaced_some(n.span()));
        }
        let at = self.some;
        let ty = self.trait_value(n, true, None);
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
    fn trait_value(&mut self, n: Node<'r>, some: bool, carrier: Option<ItemId>) -> Ty {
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
        // Static witnesses share the binder scope and canonical bounds
        // with trait values. They never request a runtime dispatch table.
        if let Some(marker) = carrier {
            let entry = last_segment(body).and_then(|t| self.reader.def(self.file, t.index()));
            let args = self.args(body);
            self.binders.pop();
            let simple = |entries: List| {
                (0..self.interner.len(entries)).all(|i| {
                    matches!(self.interner.kind(self.interner.at(entries, i)),
                        Kind::Trait(_, args) if self.interner.len(args) == 0)
                })
            };
            if let (Some(Def::Item(carrier)), [binder]) = (entry, binders.as_slice())
                && body.kind() == K::PathType
                && match args.as_slice() {
                    [subject, _] => {
                        self.reader.is_lang(carrier, "macros.field_of")
                            && matches!(self.interner.kind(*subject), Kind::Param(_))
                    }
                    [_] => self.reader.is_lang(carrier, "macros.expr"),
                    _ => false,
                }
                && let Some(&hidden) = args.last()
                && (matches!(self.interner.kind(hidden), Kind::BoundVar(0, 0))
                    || (args.len() == 1
                        && matches!(self.interner.kind(hidden), Kind::Std(Std::Snap, inner)
                        if self.interner.len(inner) == 1 && matches!(self.interner.kind(self.interner.at(inner, 0)), Kind::BoundVar(0, 0)))))
                && let Kind::Hidden(entries, flags) = self.interner.kind(*binder)
                && flags & !(HIDDEN_LINEAR | HIDDEN_COPY) == 0
                && (self.interner.len(entries) > 0 || flags & HIDDEN_COPY != 0)
                && simple(entries)
            {
                let fields = self.interner.mk_list(&args);
                let payload = self.mk(Kind::Adt(carrier, fields));
                let l = self.interner.mk_list(&binders);
                let scope = self.mk(Kind::Any(l, payload));
                let args = self.interner.mk_list(&[scope]);
                return self.mk(Kind::Adt(marker, args));
            }
            return self.error(Diagnostic::new(
                codes::MACRO_STAGE,
                "invalid static field requirement",
                form.span(),
                "expected one hidden type with simple trait bounds in `Some<|T: Trait| -> FieldOf<S, T>>`",
            ));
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
                        .help(format!("make the body hold `{name}`, as in `Box<{name}, Malloc>`")),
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
    /// The tuple type naming the component declared at `decl`, counted
    /// from the innermost, and the component's position in it.
    fn component(&self, decl: u32) -> Option<(u32, u32)> {
        self.components
            .iter()
            .rev()
            .enumerate()
            .find_map(|(depth, names)| {
                let i = names.iter().position(|&d| d == decl)?;
                Some((depth as u32, i as u32))
            })
    }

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
                Some("Send") if bound.child(K::Question).is_some() => flags |= HIDDEN_LOCAL,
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
                    Kind::Associated(id, member, ..) => Some((id, member)),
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
        let none = self.interner.mk_list(&[]);
        self.mk(Kind::Associated(id, member.index(), list, none))
    }

    /// The arguments `written` for the parameters of `member`, an associated
    /// type of trait `interface`, which are part of the projection's identity
    /// (`gen.assoc`). `Err` is what the projection is when they do not fit.
    fn member_arguments(
        &mut self,
        interface: ItemId,
        member: Node<'r>,
        written: Option<Node<'r>>,
    ) -> Result<Vec<Ty>, Ty> {
        let file = self.reader.item(interface).file;
        let name = member.child(K::Ident).unwrap().text(self.reader.text(file));
        let given: Vec<Node<'r>> = written
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|c| !c.is_token())
            .collect();
        let has_parameters =
            member.child(K::Generics).is_some() || member.child(K::Params).is_some();
        let Some(args) = written else {
            return if has_parameters {
                Err(self.unknown())
            } else {
                Ok(Vec::new())
            };
        };
        if !has_parameters {
            self.wrong_count(name, &[], given.len(), args.span());
            return Err(self.mk(Kind::Error));
        }
        if !logical_parameters_only(self.reader, file, member) {
            return Err(self.unknown());
        }
        let declared = read_generics(self.reader, file, member, &[]);
        if given.len() != declared.len() {
            self.wrong_count(name, &declared, given.len(), args.span());
            return Err(self.mk(Kind::Error));
        }
        Ok(given
            .into_iter()
            .map(|arg| self.own_index_argument(arg, interface))
            .collect())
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
        if n.child(K::ValueArgs).is_some() {
            return self.unknown();
        }
        let own = match self.member_arguments(id, member, n.child(K::GenericArgs)) {
            Ok(own) => own,
            Err(ty) => return ty,
        };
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
        let own = self.interner.mk_list(&own);
        self.mk(Kind::Associated(
            id,
            member.child(K::Ident).unwrap().index(),
            list,
            own,
        ))
    }

    /// A fixed macro has the signature of the code it places. Resolve the
    /// outer type by language item, then lower the index as an ordinary type.
    /// This path is shared by full and incremental signature collection.
    fn expression_index(&mut self, node: Node<'r>) -> Ty {
        self.code_index(node, false)
    }

    fn any_index(&self, t: Node<'r>) -> bool {
        t.kind() == K::PathType
            && last_args(t).is_none()
            && matches!(last_segment(t).and_then(|n| self.reader.def(self.file, n.index())),
                Some(Def::Builtin(i)) if (BUILTIN[i as usize].0, BUILTIN[i as usize].1) == proverb_resolve::names::ANY)
    }

    fn code_index(&mut self, node: Node<'r>, result: bool) -> Ty {
        if let Some(name) = last_segment(node) {
            match self.reader.def(self.file, name.index()) {
                Some(Def::Unresolved) | None => return self.mk(Kind::Error),
                Some(Def::Item(id)) if self.reader.std().lang_item("macros.expr") == Some(id) => {
                    let index = last_args(node);
                    let mut slots = index
                        .into_iter()
                        .flat_map(|args| args.children().filter(|c| !c.is_token()));
                    let value = slots.next();
                    let erased = index.is_none() || value.is_some_and(|t| self.any_index(t));
                    if slots.next().is_none() {
                        if erased {
                            if result {
                                return self.error(Diagnostic::new(
                                    codes::MACRO_STAGE,
                                    "the result of a macro needs a named expression type",
                                    node.span(),
                                    "write `Expr<T>` with the type the macro produces",
                                ));
                            }
                            if let Some(marker) = self.reader.std().lang_item("macros.any") {
                                return self.mk(Kind::Adt(marker, List::ANY));
                            }
                        } else if let Some(index) = value
                            && is_type_node(index.kind())
                        {
                            return self.ty(index);
                        }
                    }
                }
                _ => {}
            }
        }
        let written = node.text(self.reader.text(self.file)).trim();
        let message = if result {
            format!("an expression macro needs `Expr<T>`, found {written}")
        } else {
            format!("a macro parameter cannot have type {written}")
        };
        self.error(Diagnostic::new(
            codes::MACRO_UNSUPPORTED,
            message,
            node.span(),
            "expected code for one expression",
        ).help("import `std::macros::Expr` and write the type of the expression inside `Expr<...>`"))
    }

    /// Recognize exactly the standard Result<Expr<T>, Error>. Only
    /// the success index T is visible at the call with `!`.
    fn fallible_index(&mut self, node: Node<'r>, entry: bool) -> Option<Ty> {
        let args = last_args(node)?;
        let def = |n| self.reader.def(self.file, last_segment(n)?.index());
        let Def::Item(result) = def(node)? else {
            return None;
        };
        if self.reader.std().lang_item("result") != Some(result) {
            return None;
        }
        let mut parts = args.children().filter(|n| !n.is_token());
        let code = parts.next()?;
        let error = parts.next()?;
        if parts.next().is_some() || last_args(error).is_some() {
            return None;
        }
        let (Def::Item(expr), Def::Item(err)) = (def(code)?, def(error)?) else {
            return None;
        };
        if self.reader.std().lang_item("macros.expr") != Some(expr)
            || self.reader.std().lang_item("macros.error") != Some(err)
        {
            return None;
        }
        Some(self.code_index(code, entry))
    }

    /// A scalar stays visible during evaluation. An expression with
    /// the same index remains opaque, even in a collected sequence.
    fn macro_scalar(&mut self, node: Node<'r>) -> Option<Ty> {
        let kind = macro_scalar(self.reader, self.file, node)?;
        Some(self.mk(kind))
    }

    /// A visible tuple is distinct from Expr<(...)>. The standard
    /// structural instances cover anonymous tuples through arity 12.
    fn macro_constant(&mut self, node: Node<'r>) -> Option<Ty> {
        if node.kind() != K::TupleType {
            return self.macro_scalar(node);
        }
        let mut parts = Vec::new();
        for part in node.children().filter(|p| !p.is_token()) {
            if parts.len() == 12 || part.kind() == K::Param {
                return None;
            }
            parts.push(self.macro_constant(part)?);
        }
        let args = self.interner.mk_list(&parts);
        Some(self.mk(Kind::Tuple(args)))
    }

    /// A named record in the last slot is passed by field. Recognize
    /// the written record before projecting Expr<Record> to Record.
    fn option_record(&self, node: Node<'r>) -> bool {
        last_args(node).is_none()
            && last_segment(node)
                .and_then(|name| self.reader.def(self.file, name.index()))
                .is_some_and(|def| {
                    matches!(def, Def::Item(id)
                if self.reader.item(id).kind == ItemKind::Struct
                    && self.reader.std().lang_item("macros.expr") != Some(id)
                    && self.reader.std().lang_item("macros.const_array") != Some(id)
                    && self.reader.std().lang_item("macros.name") != Some(id)
                    && self.reader.std().lang_item("macros.fragments") != Some(id)
                    && self.reader.std().lang_item("macros.var") != Some(id)
                    && self.reader.std().lang_item("macros.error") != Some(id))
                })
    }

    /// A homogeneous variadic argument presents only the element index
    /// to each caller. Resolve both layers by identity, including aliases
    /// introduced by imports. Never treat an arbitrary container as code.
    fn variadic_index(&mut self, node: Node<'r>) -> Ty {
        if let Some(name) = last_segment(node)
            && let Some(Def::Item(id)) = self.reader.def(self.file, name.index())
            && self.reader.std().lang_item("macros.const_array") == Some(id)
            && let Some(args) = last_args(node)
        {
            let mut args = args.children().filter(|c| !c.is_token());
            if let Some(expr) = args.next()
                && is_type_node(expr.kind())
                && args.next().is_none()
            {
                return self
                    .macro_scalar(expr)
                    .unwrap_or_else(|| self.expression_index(expr));
            }
        }
        self.error(Diagnostic::new(
            codes::MACRO_UNSUPPORTED,
            "expected `ConstArray<Expr<T>>` or `ConstArray` of a scalar",
            node.span(),
            "give the type of the collected expressions",
        ))
    }

    /// A free helper's signature and explicitly typed code locals can
    /// group handles in tuples. No such group may escape into runtime data.
    pub(crate) fn signature_ty(&mut self, node: Node<'r>, at: u32) -> Ty {
        self.ty_at(node, Some(at))
    }

    fn args(&mut self, path: Node<'r>) -> Vec<Ty> {
        self.generic_arguments(last_args(path), &[])
    }

    pub(crate) fn generic_arguments(
        &mut self,
        written: Option<Node<'r>>,
        parameters: &[Generic],
    ) -> Vec<Ty> {
        self.generic_arguments_at(written, parameters, None)
    }

    fn generic_arguments_at(
        &mut self,
        written: Option<Node<'r>>,
        parameters: &[Generic],
        signature: Option<u32>,
    ) -> Vec<Ty> {
        match written {
            Some(args) => args
                .children()
                // a binding `N = U` is not an argument
                .filter(|c| !c.is_token() && c.kind() != K::TypeBinding)
                .enumerate()
                .map(|(i, arg)| {
                    if let Some(p) = parameters.get(i) {
                        if let Some(expected) = p.opaque_index {
                            return self.index_argument(arg, expected);
                        }
                        if p.kind == GenericKind::Logical {
                            return self.logical_argument(arg);
                        }
                        if p.kind == GenericKind::Const {
                            return if p.counts {
                                self.const_argument(arg)
                            } else {
                                self.unknown()
                            };
                        }
                        if let Some(error) = p.logical_argument_error(self.reader, self.file, arg) {
                            return self.error(error);
                        }
                    }
                    if is_type_node(arg.kind()) {
                        self.ty_at(arg, signature)
                    } else {
                        // A literal or an expression is a const or logical argument.
                        self.unknown()
                    }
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
            let item = self.reader.item(owner);
            let decl = self.reader.node(item.file, item.node);
            scope.push(self_generic(local_self(self.reader, item.file, decl)));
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
                target: self.target,
                interner: &mut *self.interner,
                file,
                generics: &scope,
                scoped_indices: None,
                value_params: Vec::new(),
                body_locals: false,
                field_params: Vec::new(),
                components: Vec::new(),
                own_indices: Vec::new(),
                keep_own_indices: false,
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
            };
            let ty = match (p.kind, p.opaque_index) {
                (_, Some(expected)) => inner.index_argument(default, expected),
                (GenericKind::Type, _) => inner.ty(default),
                (GenericKind::Const, _) if p.counts => inner.const_argument(default),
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
        let d = Self::count_error(name, params, given, at);
        self.diags.push((self.file, d));
    }

    /// The error for a data type written with too few arguments. It names
    /// the parameters left out, and says how to accept any argument there
    /// before naming one, since a signature that names one takes no other.
    fn missing_arguments(
        &mut self,
        id: ItemId,
        params: &[Generic],
        written: Option<Node<'r>>,
        given: usize,
        at: Span,
    ) {
        let item = self.reader.item(id);
        let d = Self::count_error(&item.name, params, given, at);
        let missing: Vec<&Generic> = params[given..]
            .iter()
            .filter(|p| p.default.is_none())
            .collect();
        // only a type parameter stands for any type
        if missing.iter().any(|p| p.kind != GenericKind::Type) {
            self.diags.push((self.file, d));
            return;
        }
        let source = self.reader.text(item.file);
        let declared: Vec<String> = missing
            .iter()
            .map(|p| {
                let bounds: Vec<&str> = p
                    .bound_nodes
                    .iter()
                    .map(|&n| self.reader.node(item.file, n).text(source).trim())
                    .collect();
                if bounds.is_empty() {
                    p.name.clone()
                } else {
                    format!("{}: {}", p.name, bounds.join(" + "))
                }
            })
            .collect();
        let mut arguments: Vec<&str> = match written {
            Some(list) => (list.children())
                .filter(|c| !c.is_token() && c.kind() != K::TypeBinding)
                .map(|n| n.text(self.reader.text(self.file)).trim())
                .collect(),
            None => vec![],
        };
        arguments.extend(missing.iter().map(|p| p.name.as_str()));
        let d = d
            .note(format!("left out: `{}`", declared.join("`, `")))
            .help(format!(
                "To accept any type there, declare `<{}>` on the function or type this is in, and write `{}<{}>`. To accept one only, write that type instead.",
                declared.join(", "),
                item.name,
                arguments.join(", "),
            ));
        self.diags.push((self.file, d));
    }

    fn count_error(name: &str, params: &[Generic], given: usize, at: Span) -> Diagnostic {
        let wanted = params.iter().filter(|p| p.default.is_none()).count();
        let all = params.len();
        let takes = if wanted == all {
            format!("{all} generic argument{}", if all == 1 { "" } else { "s" })
        } else {
            format!("{wanted} to {all} generic arguments")
        };
        Diagnostic::new(
            codes::WRONG_COUNT,
            format!(
                "`{name}` takes {takes}, and {given} {} given",
                if given == 1 { "is" } else { "are" }
            ),
            at,
            format!("{given} here"),
        )
    }

    pub(crate) fn applied_data(&mut self, id: ItemId, written: Option<Node<'r>>, at: Span) -> Ty {
        self.applied_data_at(id, written, at, None)
    }

    fn applied_data_at(
        &mut self,
        id: ItemId,
        written: Option<Node<'r>>,
        at: Span,
        signature: Option<u32>,
    ) -> Ty {
        let item = self.reader.item(id);
        let parameters = generics_of(self.reader, id);
        let args = self.generic_arguments_at(written, &parameters, signature);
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
            self.missing_arguments(id, &parameters, written, given, list);
            for (argument, parameter) in args.iter_mut().zip(&parameters).skip(given) {
                if parameter.default.is_none() {
                    *argument = self.interner.mk(Kind::Error);
                }
            }
        }
        let l = self.interner.mk_list(&args);
        let full = self.mk(Kind::Adt(id, l));
        self.note_filled(reference, &parameters, &args, given, full);
        if let Some(d) =
            crate::objects::foreign_argument(self.reader, self.file, id, self.interner, &args, list)
        {
            self.diags.push((self.file, d));
        }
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
            // the associated type member's own logical parameter: the
            // index terms of a projection are outside its identity, and
            // elaboration reads them from the written value
            if self.own_indices.contains(&decl) {
                return if self.keep_own_indices {
                    self.mk(Kind::LocalIndex(decl, expected))
                } else {
                    self.unknown()
                };
            }
            // a logical binder of a trait value type around (`gen.any.type`)
            if let Some((depth, i, hidden)) = self.binder(decl)
                && hidden.is_none_or(|h| matches!(self.interner.kind(h), Kind::HiddenValue(_)))
            {
                return self.mk(Kind::BoundVar(depth, i));
            }
            if let Some(&key) = self.scoped_indices.and_then(|keys| keys.get(&decl))
                && matches!(self.interner.kind(key), Kind::ScopedIndex(_, item) if item == expected)
            {
                return key;
            }
            if let Some((i, _)) = self.generics.iter().enumerate().find(|(_, parameter)| {
                parameter.decl == decl && parameter.opaque_index == Some(expected)
            }) {
                return self.mk(Kind::Param(i as u32));
            }
            // a value of the opaque type that the signature or body names
            // is an index as a value of any logical type is
            // (`types.param.index`)
            if self.names_value_of(decl, expected)
                && let Some(t) = self.named_value(decl)
            {
                return t;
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
                            && declared_class(self.reader, id).logical)
                    })
            })
        {
            // Fully public logical aggregates still lack a runtime index
            // representation. Keep the earlier source fragment pending;
            // an unknown argument cannot construct a checked indexed shape.
            return self.unknown();
        }
        // `types.param.index` (RFC 0080): any other variable (an earlier
        // parameter, field or named result), a named constant or a written
        // term (`{e}`) may stand for an opaque index too, known as written
        // as for any logical index (`logical_argument`). A generic
        // parameter of another type is still not one.
        if arg.kind() != K::PathType
            || binding.is_some_and(|decl| self.generics.iter().all(|p| p.decl != decl))
            || last_segment(arg)
                .and_then(|name| self.reader.def(self.file, name.index()))
                .is_some_and(
                    |d| matches!(d, Def::Item(id) if self.reader.item(id).kind == ItemKind::Const),
                )
        {
            return self.logical_argument(arg);
        }
        let expected = &self.reader.item(expected).name;
        self.error(Diagnostic::new(
            codes::MISMATCH,
            format!("expected a logical parameter of type `{expected}` as this index"),
            arg.span(),
            "this is not a parameter of the required logical type",
        ))
    }

    /// An index argument of an associated type projection (`Inside<k>`,
    /// `gen.assoc`): as any logical argument, except that a member's own
    /// parameter, inside an implementation's value of that member, is
    /// itself where the trait solver reads the value at its parameters
    /// and unknown elsewhere, as an ordinary index argument is.
    fn own_index_argument(&mut self, arg: Node<'r>, interface: ItemId) -> Ty {
        // a term argument that is a name, `{k}`, is that name
        let arg = braced_name(arg).unwrap_or(arg);
        if let Some(decl) = index_binding(self.reader, self.file, arg)
            && self.own_indices.contains(&decl)
        {
            return if self.keep_own_indices {
                self.mk(Kind::LocalIndex(decl, interface))
            } else {
                self.unknown()
            };
        }
        self.logical_argument(arg)
    }

    /// The argument written for a logical parameter that is not an opaque
    /// key (`types.param.index`): a logical parameter in scope, a logical
    /// binder of a trait value type, or a numeral. Another name, as a
    /// field a field type depends on, is known only as written: it is
    /// unknown here, and agrees with every argument, as a term in a body
    /// does.
    /// The argument written for a const parameter of type `usize`, or as
    /// an array's length (`types.arg.const`).
    pub(crate) fn const_argument(&mut self, arg: Node<'r>) -> Ty {
        for ty in crate::constants::measured(self.reader, self.file, arg) {
            self.ty(ty);
        }
        let cx = crate::constants::ConstCx {
            reader: self.reader,
            target: self.target,
            heads: self.heads,
            signature: !self.body_locals,
        };
        match crate::count::read(cx, self.generics, self.file, arg) {
            Ok(count) => self.mk(count.kind()),
            Err(NoCount::Wrong(d)) => self.error(*d),
            Err(NoCount::Open) => self.unknown(),
        }
    }

    /// The alignment `n` that the struct `name` is declared with
    /// (`layout.repr.align`). `foreign` is an `extern struct`, and `bytes`
    /// says that some field has bytes, as far as its declaration tells.
    fn declared_align(&mut self, owner: ItemId, foreign: bool, bytes: bool, n: Node<'r>) -> Ty {
        let name = &self.reader.item(owner).name;
        let wrong =
            |message: String, label: &str| Diagnostic::new(codes::REPR, message, n.span(), label);
        if foreign {
            return self.error(
                wrong(
                    format!("`{name}` is an `extern struct`, which has C's alignment"),
                    "not the alignment that C gives it",
                )
                .help("remove the attribute, or declare the struct without `extern`"),
            );
        }
        if !bytes {
            return self.error(
                wrong(
                    format!("`{name}` has no field with bytes"),
                    "a value without bytes is not aligned",
                )
                .help("remove the attribute"),
            );
        }
        if crate::count::self_alignment(self.reader, owner, self.file, n) {
            return self.error(
                wrong(
                    format!("the alignment of `{name}` depends on its own layout"),
                    "this constant needs the layout before the alignment is known",
                )
                .help("use an alignment independent of this struct's size, alignment and offsets"),
            );
        }
        let align = self.const_argument(n);
        if let Kind::Numeral(value) = self.interner.kind(align)
            && proverb_target::alignment(value).is_none()
        {
            let label = match value.is_power_of_two() {
                true => "over the largest alignment",
                false => "not a power of two",
            };
            return self.error(
                wrong(format!("a value cannot be aligned to {value}"), label)
                    .note("an alignment is a power of two of at most 268435456, which is 2^28"),
            );
        }
        align
    }

    pub(crate) fn logical_argument(&mut self, arg: Node<'r>) -> Ty {
        if let Some(n) = numeral_argument(self.reader.text(self.file), arg) {
            return self.mk(Kind::Numeral(n));
        }
        // a logical constant, by its name (`const.logical`)
        if matches!(arg.kind(), K::PathType | K::PathExpr)
            && let Some(Def::Item(id)) =
                last_segment(arg).and_then(|tok| self.reader.def(self.file, tok.index()))
            && self.reader.item(id).kind == ItemKind::Const
            && logical_const(self.reader, id)
        {
            return self.mk(Kind::Constant(id));
        }
        if let Some(decl) = index_binding(self.reader, self.file, arg) {
            // an associated type member's own logical parameter, as in
            // `index_argument_with_binding`
            if self.own_indices.contains(&decl) {
                return if self.keep_own_indices {
                    self.mk(Kind::LocalTerm(decl))
                } else {
                    self.unknown()
                };
            }
            if let Some((depth, i, hidden)) = self.binder(decl)
                && hidden.is_none_or(|h| matches!(self.interner.kind(h), Kind::HiddenValue(_)))
            {
                return self.mk(Kind::BoundVar(depth, i));
            }
            if let Some(i) = self
                .generics
                .iter()
                .position(|p| p.decl == decl && p.kind != GenericKind::Type)
            {
                return self.mk(Kind::Param(i as u32));
            }
            if let Some(t) = self.named_value(decl) {
                return t;
            }
        }
        // in a body, a term that is no name (`Raw<a, {1 << 20}>`) is the
        // index as written, which Core compares with the others
        if self.body_locals && !matches!(arg.kind(), K::PathType | K::PathExpr | K::Hole) {
            return self.mk(Kind::ArgTerm(arg.index()));
        }
        self.unknown()
    }

    /// The logical argument that names the value declared at `decl`: a
    /// parameter of the signature, a field or a tuple's component before
    /// this one, or a local of the body.
    fn named_value(&mut self, decl: u32) -> Option<Ty> {
        // the key a `using` block names (`ops.using.key`)
        if let Some(&key) = self.scoped_indices.and_then(|keys| keys.get(&decl)) {
            return Some(key);
        }
        if let Some(i) = self.value_params.iter().position(|&p| p == decl) {
            return Some(self.mk(Kind::ValueParam(i as u32)));
        }
        if let Some(i) = self.field_params.iter().position(|&p| p == decl) {
            return Some(self.mk(Kind::FieldParam(i as u32)));
        }
        if let Some((depth, i)) = self.component(decl) {
            return Some(self.mk(Kind::Component(depth, i)));
        }
        (self.body_locals && self.generics.iter().all(|p| p.decl != decl))
            .then(|| self.mk(Kind::LocalTerm(decl)))
    }

    /// Whether the value declared at `decl` can be of the opaque logical
    /// type `expected`: its written type is, or it has none, as a local
    /// has, whose type elaboration checks.
    fn names_value_of(&self, decl: u32, expected: ItemId) -> bool {
        let Some(written) = self
            .reader
            .node(self.file, decl)
            .parent()
            .and_then(|p| p.children().find(|c| is_type_node(c.kind())))
        else {
            return true;
        };
        last_segment(written.unparenthesized_type())
            .and_then(|name| self.reader.def(self.file, name.index()))
            .is_some_and(|def| opaque_index_type(self.reader, def) == Some(expected))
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
            let mut arguments = last_args(path)
                .into_iter()
                .flat_map(|written| written.children())
                .filter(|argument| !argument.is_token() && argument.kind() != K::TypeBinding)
                .enumerate()
                .map(|(i, argument)| self.trait_argument(argument, parameters.get(i)))
                .collect::<Vec<_>>();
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
            let none = self.interner.mk_list(&[]);
            let projection = self.mk(Kind::Associated(interface, member.index(), l, none));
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
        if let Some(error) =
            parameter.and_then(|p| p.logical_argument_error(self.reader, self.file, node))
        {
            return self.error(error);
        }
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
        self.bounds_within(None, decl)
    }

    /// The bounds of `decl` after those of `outer`, the implementation whose
    /// member it is and how many parameters that has: they hold in its
    /// members (`gen.impl.conditional`), which list them first and as it
    /// does.
    fn bounds_within(
        &mut self,
        outer: Option<(Node<'r>, usize)>,
        decl: Node<'r>,
    ) -> Vec<TraitApplication> {
        let mut out = vec![];
        let mut from = 0;
        for (part, to) in outer.into_iter().chain([(decl, self.generics.len())]) {
            for i in from..to {
                let receiver = self.interner.mk(Kind::Param(i as u32));
                let nodes = &self.generics[i].bound_nodes;
                out.extend(self.requirements(receiver, nodes));
            }
            from = to;
            out.extend(self.where_bounds(part));
            // A generated impl can repeat a bound already inherited from
            // the subject. Keep the same evidence prefix for the impl and
            // each member, in first occurrence order. Compare resolved
            // applications including the receiver and trait arguments.
            if part.kind() == K::ImplItem {
                let mut i = 1;
                while i < out.len() {
                    if out[..i].contains(&out[i]) {
                        out.remove(i);
                    } else {
                        i += 1;
                    }
                }
            }
        }
        out
    }

    /// The trait bounds the `where` clause of a declaration writes.
    fn where_bounds(&mut self, decl: Node<'r>) -> Vec<TraitApplication> {
        let mut out = vec![];
        for predicate in where_predicates(decl) {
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
            let mut send = true;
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
                    Some("Send") if bound.child(K::Question).is_some() => send = false,
                    Some("Logical") => logical = true,
                    _ => {}
                }
            }
            let own: Vec<u32> = member
                .child(K::Generics)
                .into_iter()
                .flat_map(|g| g.children())
                .filter_map(|p| p.child(K::Ident))
                .map(|name| name.index())
                .collect();
            let has_own = !own.is_empty();
            let outer = std::mem::replace(&mut self.own_indices, own);
            let written = member.children().find(|c| is_type_node(c.kind()));
            let value = written.map(|t| self.ty(t));
            // the value again with its own indices named, for the solver
            let indexed_value = match written {
                Some(t) if has_own => {
                    // what is wrong with it was reported with `value`
                    let reported = self.diags.len();
                    self.keep_own_indices = true;
                    let v = self.ty(t);
                    self.keep_own_indices = false;
                    self.diags.truncate(reported);
                    Some(v)
                }
                _ => None,
            };
            self.own_indices = outer;
            let bounds = if let Some(app) = application {
                let parts = std::iter::once(app.receiver)
                    .chain(app.arguments.iter().copied())
                    .collect::<Vec<_>>();
                let args = self.interner.mk_list(&parts);
                let none = self.interner.mk_list(&[]);
                let projection =
                    self.mk(Kind::Associated(app.interface, token.index(), args, none));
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
                        .find_map(Node::bound_type)
                    {
                        Some(bound) => self.ty(bound),
                        None => self.unknown(),
                    };
                    Some(LogicalIndex {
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
                send,
                logical,
                indexed: member.child(K::Generics).is_some() || member.child(K::Params).is_some(),
                bounds,
                value,
                indexed_value,
            });
        }
        out
    }

    /// Resolve the transitive supertraits of a short associated path,
    /// preserving distinct applications of the same interface.
    fn inherited_applications(&mut self, applications: &mut Vec<TraitApplication>) -> bool {
        let mut next = 0;
        while next < applications.len() {
            if applications.len() > crate::queries::CLOSURE_LIMIT {
                return false;
            }
            let app = &applications[next];
            next += 1;
            let item = self.reader.item(app.interface);
            let Some(bounds) = self.reader.node(item.file, item.node).child(K::Bounds) else {
                continue;
            };
            let nodes: Vec<_> = bounds
                .children()
                .filter(|b| b.kind() == K::Bound)
                .map(|b| b.index())
                .collect();
            let decl = self.reader.node(item.file, item.node);
            let mut params = vec![self_generic(local_self(self.reader, item.file, decl))];
            params.extend(generics_of(self.reader, app.interface));
            let args: Vec<_> = std::iter::once(app.receiver)
                .chain(app.arguments.iter().copied())
                .collect();
            if args.len() != params.len() {
                continue;
            }
            let receiver = self.mk(Kind::Param(0));
            let mut inner = Lower {
                some: SomeAt::No,
                heads: self.heads,
                reader: self.reader,
                target: self.target,
                interner: &mut *self.interner,
                file: item.file,
                generics: &params,
                scoped_indices: None,
                value_params: Vec::new(),
                body_locals: false,
                field_params: Vec::new(),
                components: Vec::new(),
                self_ty: Some(receiver),
                diags: &mut Vec::new(),
                aliases: self.aliases,
                expanding: self.expanding.clone(),
                binders: Vec::new(),
                extra_bounds: &[],
                own_indices: Vec::new(),
                keep_own_indices: false,
                trait_context: None,
                short_queries: self.short_queries.clone(),
                filled: None,
                equalities: Vec::new(),
            };
            for parent in inner.requirements(receiver, &nodes) {
                let inherited = parent.instantiate(self.interner, &args);
                if !applications.contains(&inherited) {
                    applications.push(inherited);
                }
            }
        }
        true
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
                match kind {
                    Kind::Adt(id, args) if self.interner.len(args) == 0 => {
                        Some(crate::associated::Root::Data(id))
                    }
                    _ => crate::associated::primitive(kind),
                }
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
                    self.mk(crate::associated::primitive_kind(i))
                }
            };
            if !self.body_locals {
                self.heads.ask(root);
            }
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
        // Signature shards can precede the merged trait table. Read the
        // same supertrait headers in their declaring scope, then substitute
        // the actual receiver and arguments before selecting a projection.
        if !concrete_receiver && !self.inherited_applications(&mut applications) {
            self.short_queries.pop();
            return self.unknown();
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
            let own = match self.member_arguments(
                app.interface,
                member,
                segs.get(1).and_then(|s| s.child(K::GenericArgs)),
            ) {
                Ok(own) => own,
                Err(ty) => {
                    self.short_queries.pop();
                    return ty;
                }
            };
            let parts = std::iter::once(app.receiver)
                .chain(app.arguments)
                .collect::<Vec<_>>();
            let args = self.interner.mk_list(&parts);
            let own = self.interner.mk_list(&own);
            let projection = self.mk(Kind::Associated(
                app.interface,
                member.child(K::Ident).unwrap().index(),
                args,
                own,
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

    pub(crate) fn path(&mut self, n: Node<'r>) -> Ty {
        self.path_in(n, None)
    }

    fn path_in(&mut self, n: Node<'r>, signature: Option<u32>) -> Ty {
        let Some(last) = last_segment(n) else {
            return self.unknown();
        };
        let def = self.reader.def(self.file, last.index());
        // These types are already fully applied. Once lowered, a primitive
        // or parameter carries no place to retain arguments for a later check.
        if let Some(args) = last_args(n).or_else(|| n.child(K::ValueArgs))
            && match def {
                Some(Def::Builtin(i)) => {
                    let (name, class, _) = BUILTIN[i as usize];
                    class == "prim" || matches!(name, "Nat" | "Int" | "Prop")
                }
                Some(Def::Local(local)) => matches!(
                    local.kind,
                    LocalKind::Generic | LocalKind::Hidden | LocalKind::Binder
                ),
                Some(Def::SelfType) => true,
                _ => false,
            }
        {
            return self.error(Diagnostic::new(
                codes::WRONG_COUNT,
                "this type does not take arguments",
                args.span(),
                "remove these arguments",
            ));
        }
        if let Some(arguments) = n.child(K::ValueArgs) {
            let Some(Def::Item(id)) = def else {
                return self.unknown();
            };
            let item = self.reader.item(id);
            let declaration = self.reader.node(item.file, item.node);
            let Some(indices) = declaration.child(K::Params) else {
                // a type without value indices takes its logical arguments
                // between `<` and `>` (`types.param.index`)
                return self.error(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("`{}` takes no value indices", item.name),
                        arguments.span(),
                        "remove these indices",
                    )
                    .help("write its logical arguments with its other generic arguments, between `<` and `>`"),
                );
            };
            if item.kind != ItemKind::Struct || !declared_class(self.reader, id).logical {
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
            // share ledger checks the actual terms at construction and transfer.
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
                        let model = reader.std().lang_item("model");
                        return crate::snap_of(
                            &mut *self.interner,
                            |id| declared_class(reader, id).logical,
                            model,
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
            Some(Def::Builtin(i)) if matches!(BUILTIN[i as usize].0, "Ptr" | "Static") => {
                let s = match BUILTIN[i as usize].0 {
                    "Static" => Std::Static,
                    _ => Std::Ptr,
                };
                let mut args = self.args(n);
                args.resize_with(s.params(), || self.interner.mk(Kind::Unknown));
                let l = self.interner.mk_list(&args);
                self.mk(Kind::Std(s, l))
            }
            Some(Def::Builtin(i))
                if (BUILTIN[i as usize].0, BUILTIN[i as usize].1)
                    == proverb_resolve::names::ANY =>
            {
                self.any_type(n, None)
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
                if item.name == "Some" && self.reader.is_lang(id, "macros.some") {
                    if !signature.is_some_and(|at| {
                        self.body_locals
                            || self.reader.unrecorded().files[self.file.0 as usize]
                                .local_functions
                                .binary_search(&at)
                                .is_err()
                    }) {
                        if self.body_locals
                            && n.parent().is_some_and(|p| p.kind() == K::GenericArgs)
                        {
                            return self.error(
                                Diagnostic::new(
                                    codes::MACRO_STAGE,
                                    "a static witness cannot be nested in a type argument",
                                    n.span(),
                                    "require gives a field with evidence directly",
                                )
                                .help("write the static witness as the target type"),
                            );
                        }
                        return self.error(Diagnostic::new(
                            codes::MACRO_STAGE,
                            "a static witness is a compile-time value",
                            n.span(),
                            "write the target in a macro computation",
                        ));
                    }
                    return self.any_type(n, Some(id));
                }
                // Only a generated computing environment can store these
                // descriptors outside an ordinary helper signature.
                let callback = || {
                    matches!(
                        item.name.as_str(),
                        "Field" | "Trait" | "Generic" | "Attrs" | "Name" | "Type" | "Expr"
                    ) && proverb_resolve::macro_code::guest_declaration(
                        self.reader.text(self.file),
                        n,
                    )
                };
                let descriptor = || {
                    // A narrowing intrinsic returns an optional view. Its
                    // signature is written in std, outside a producer.
                    if matches!(item.name.as_str(), "Struct" | "Enum")
                        && self.reader.std().in_std(self.reader.module(self.file))
                        && let Some(method) = std::iter::successors(n.parent(), |p| p.parent())
                            .find(|p| p.kind() == K::FnItem)
                        && matches!(
                            proverb_resolve::lang_attr(method, self.reader.text(self.file))
                                .as_deref(),
                            Some("macros.decl.as_struct" | "macros.decl.as_enum")
                        )
                    {
                        return true;
                    }
                    if self.file == item.file
                        && (self.reader.is_lang(id, "macros.variant")
                            || self.reader.is_lang(id, "macros.binding")
                            || self.reader.is_lang(id, "macros.decl"))
                    {
                        return true;
                    }
                    signature.is_some_and(|at| {
                        self.reader.unrecorded().files[self.file.0 as usize]
                            .local_functions
                            .binary_search(&at)
                            .is_err()
                    }) || callback()
                };
                // Bare Struct denotes one generated declaration, not a
                // view of an unspecified subject. Never form Struct<>.
                if item.name == "Struct"
                    && self.reader.std().lang_item("macros.struct") == Some(id)
                    && last_args(n).is_none()
                    && descriptor()
                    && let Some(record) = self.reader.std().lang_item("macros.record")
                {
                    let args = self.interner.mk_list(&[]);
                    return self.mk(Kind::Adt(record, args));
                }
                // Sequences have a shared representation. Check the public
                // category at the *use*, before entering the alias's file.
                if item.kind == ItemKind::Type
                    && self.file != item.file
                    && self.reader.fragment_alias(id)
                {
                    let helper = signature.is_some_and(|at| {
                        self.reader.unrecorded().files[self.file.0 as usize]
                            .local_functions
                            .binary_search(&at)
                            .is_err()
                    });
                    if !helper || last_args(n).is_some() {
                        return self.error(Diagnostic::new(
                            codes::MACRO_STAGE,
                            format!("`{}` is a compile-time marker", item.name),
                            n.span(),
                            "use the sequence category in a macro or its helper",
                        ));
                    }
                }
                match item.kind {
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union => {
                        if (item.name == "Pat"
                                && self.reader.std().lang_item("macros.pat") == Some(id))
                            || (item.name == "Enum"
                                && self.reader.std().lang_item("macros.enum") == Some(id) && !descriptor())
                            || (item.name == "Decl"
                                && self.reader.std().lang_item("macros.decl") == Some(id) && !descriptor())
                            || (((item.name == "Type"
                                && self.reader.std().lang_item("macros.type") == Some(id))
                                || (item.name == "Struct"
                                && self.reader.std().lang_item("macros.struct") == Some(id))
                                || (item.name == "Impl"
                                    && self.reader.std().lang_item("macros.impl") == Some(id)))
                                && !descriptor())
                            // The category was checked before entering its definition.
                            // A fragment can be declared in a lower library layer.
                            || (self.reader.fragment_entry(id, &item.name)
                                && !(item.name == "Fn" && signature.is_some_and(|at|
                                    self.reader.std().record_input(self.file, at)))
                                && !self.expanding.last().is_some_and(|&alias| self.reader.fragment_alias(alias))
                                && !(matches!(item.name.as_str(), "Field" | "Trait" | "Generic" | "Attrs" | "Variant" | "VariantBinding" | "VariantPattern" | "VariantPayload")
                                    && descriptor()))
                            || (self.file != item.file
                                && item.name == "Fragments"
                                && self.reader.std().lang_item("macros.fragments") == Some(id)
                                // The public sequence aliases and operator impls live
                                // together above the storage type in foundation.
                                && !self.reader.std().lang_item("macros.items")
                                    .is_some_and(|items| self.reader.item(items).file == self.file))
                        {
                            return self.error(Diagnostic::new(
                                codes::MACRO_STAGE,
                                format!("`{}` is a compile-time marker", item.name),
                                n.span(),
                                "use this code type as a macro result",
                            ));
                        }
                        // The outer Result of a free helper carries ordinary
                        // computation values in either arm. Keep all ordinary
                        // generic argument checks and stage only its payloads.
                        if signature.is_some()
                            && n.parent().is_some_and(|p| p.kind() == K::Ret)
                            && self.reader.std().lang_item("result") == Some(id)
                        {
                            return self.applied_data_at(id, last_args(n), last.span(), signature);
                        }
                        if ((item.name == "Name"
                            && self.reader.std().lang_item("macros.name") == Some(id))
                            || (item.name == "Var"
                                && self.reader.std().lang_item("macros.var") == Some(id))
                            || (item.name == "Error"
                                && self.reader.std().lang_item("macros.error") == Some(id)))
                            && !self.reader.std().in_std(self.reader.module(self.file))
                            && !descriptor()
                        {
                            return self.error(Diagnostic::new(
                                codes::MACRO_STAGE,
                                format!("`{}` is available while building code", item.name),
                                n.span(),
                                "this position requires an ordinary type",
                            ));
                        }
                        // Var<Any> hides its index until a checked binding.
                        // Resolve the marker by identity, like Expr<Any>.
                        if item.name == "Var"
                            && self.reader.std().lang_item("macros.var") == Some(id)
                            && let Some(args) = last_args(n)
                            && {
                                let mut args = args.children().filter(|c| !c.is_token());
                                args.next().is_some_and(|t| self.any_index(t))
                                    && args.next().is_none()
                            }
                            && let Some(marker) = self.reader.std().lang_item("macros.any")
                        {
                            let ty = self.mk(Kind::Adt(marker, List::ANY));
                            let args = self.interner.mk_list(&[ty]);
                            return self.mk(Kind::Adt(id, args));
                        }
                        if item.name == "ConstArray"
                            && self.reader.std().lang_item("macros.const_array") == Some(id)
                            && !self.reader.std().in_std(self.reader.module(self.file))
                        {
                            // A helper can accept the same elements as a
                            // macro collects, including immutable scalars.
                            if let Some(at) = signature
                                && self.reader.unrecorded().files[self.file.0 as usize]
                                    .local_functions
                                    .binary_search(&at)
                                    .is_err()
                                && let Some(args) = last_args(n)
                            {
                                let mut parts = args.children().filter(|c| !c.is_token());
                                if let Some(element) = parts.next()
                                    && parts.next().is_none()
                                    && is_type_node(element.kind())
                                {
                                    let element = if let Some(ty) = self.macro_scalar(element) {
                                        ty
                                    } else {
                                        self.ty_at(element, signature)
                                    };
                                    let args = self.interner.mk_list(&[element]);
                                    return self.mk(Kind::Adt(id, args));
                                }
                            }
                            return self.error(Diagnostic::new(
                                codes::MACRO_STAGE,
                                "`ConstArray` is a sequence available during macro evaluation",
                                n.span(),
                                "write `..xs: ConstArray<Expr<T>>` on a macro",
                            ));
                        }
                        if item.name == "Expr"
                            && self.reader.std().lang_item("macros.expr") == Some(id)
                            && !self.reader.std().in_std(self.reader.module(self.file))
                        {
                            if descriptor() {
                                let ty = self.expression_index(n);
                                let args = self.interner.mk_list(&[ty]);
                                return self.mk(Kind::Adt(id, args));
                            }
                            self.diags.push((
                                self.file,
                                Diagnostic::new(
                                    codes::MACRO_STAGE,
                                    "`Expr` describes code for an expression",
                                    n.span(),
                                    "this position requires an ordinary type",
                                )
                                .help("write the type of the expression here, such as `u32`"),
                            ));
                            return self.unknown();
                        }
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
                    None => self
                        .self_ty
                        .filter(|_| declaring::subject_alias(self.reader, self.file, n, local.decl))
                        .unwrap_or_else(|| self.unknown()),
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
        let decl = self.reader.node(file, node);
        let generics = read_generics(self.reader, file, decl, &[]);
        // An alias carries the same logical and const arguments as its
        // expansion. Losing one here could hide a key on re-packaging.
        let mut args = self.generic_arguments(last_args(at), &generics);
        if args.len() < generics.len() {
            self.fill_defaults(id, &generics, &mut args, None);
        }
        let Some(target) = decl.children().find(|c| {
            !c.is_token() && !matches!(c.kind(), K::Generics | K::Vis | K::Attr | K::Bounds)
        }) else {
            return self.unknown();
        };
        let ty = self.in_definition(file, target, &declared, Some(id));
        // the alias's parameters are its arguments here
        self.interner.subst(ty, &args)
    }

    fn in_definition(
        &mut self,
        file: FileId,
        target: Node<'r>,
        generics: &[Generic],
        alias: Option<ItemId>,
    ) -> Ty {
        if let Some(id) = alias {
            self.expanding.push(id);
        }
        let mut inner = Lower {
            heads: self.heads,
            reader: self.reader,
            target: self.target,
            interner: &mut *self.interner,
            file,
            generics,
            scoped_indices: None,
            value_params: Vec::new(),
            body_locals: false,
            field_params: Vec::new(),
            components: Vec::new(),
            own_indices: Vec::new(),
            keep_own_indices: false,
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
        };
        let ty = inner.ty(target);
        self.expanding = inner.expanding;
        if alias.is_some() {
            self.expanding.pop();
        }
        ty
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
                    return declared_class(reader, id).logical;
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

/// Whether the trait `id` declares its associated type member with the name
/// at `token` `Logical` (`type Key: Logical`): a value of it is a logical
/// value.
pub(crate) fn associated_logical(reader: &Reader<'_>, id: ItemId, token: u32) -> bool {
    let item = reader.item(id);
    reader
        .node(item.file, item.node)
        .child(K::ItemList)
        .into_iter()
        .flat_map(|l| l.children())
        .filter(|m| m.kind() == K::TypeItem)
        .filter(|m| m.child(K::Ident).is_some_and(|t| t.index() == token))
        .flat_map(|m| m.child(K::Bounds).into_iter().flat_map(|b| b.children()))
        .filter(|b| b.kind() == K::Bound && b.child(K::Question).is_none())
        .any(|b| {
            let def = b
                .child(K::PathType)
                .and_then(last_segment)
                .and_then(|t| reader.def(item.file, t.index()));
            std_name(def).is_some_and(|(n, _, _)| n == "Logical")
        })
}

/// Whether the item is an opaque logical type, whose values only its
/// module reads (`types.logical.opaque`).
pub(crate) fn opaque_type(reader: &Reader<'_>, item: ItemId) -> bool {
    opaque_index_type(reader, Def::Item(item)) == Some(item)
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
                && declared_class(reader, id).logical)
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
        target: lower.target,
        interner: &mut *lower.interner,
        file,
        generics: &[],
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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

/// The parameters written in `(p: T, ..)` of a declared proposition, of one
/// of its arms, or of an opaque permission: each the token that declares it
/// and its written type. The parser has reported one without either.
pub(crate) fn written_parameters<'t>(of: Node<'t>) -> impl Iterator<Item = (Node<'t>, Node<'t>)> {
    of.child(K::Params)
        .into_iter()
        .flat_map(|ps| ps.children())
        .filter(|c| c.kind() == K::Param)
        .filter_map(|p| {
            let written = p.children().find(|c| is_type_node(c.kind()))?;
            Some((p.child(K::Ident)?, written))
        })
}

/// The arms written in a declared proposition's `{ .. }`, in order.
pub(crate) fn written_arms<'t>(decl: Node<'t>) -> impl Iterator<Item = Node<'t>> {
    decl.children().filter(|c| c.kind() == K::PropCtor)
}

/// The operator of a binary expression, as written.
pub(crate) fn operator<'s>(n: Node<'_>, text: &'s str) -> &'s str {
    let mut tokens = n.children().filter(|c| c.is_token());
    let Some(first) = tokens.next() else {
        return "";
    };
    let last = tokens.last().unwrap_or(first);
    &text[first.span().start as usize..last.span().end as usize]
}

/// The parts of an arm's condition (`logic.prop.decl.parts`): the operands
/// of the chain of `&&` that ends its block, or the whole final expression.
pub(crate) fn condition_parts<'t>(arm: Node<'t>, text: &str) -> Vec<Node<'t>> {
    fn operands<'t>(e: Node<'t>, text: &str, out: &mut Vec<Node<'t>>) {
        if e.kind() == K::BinExpr && operator(e, text) == "&&" {
            for c in e.children().filter(|c| !c.is_token()) {
                operands(c, text, out);
            }
        } else {
            out.push(e);
        }
    }
    let mut out = Vec::new();
    if let Some(last) = arm
        .child(K::Block)
        .and_then(|b| b.children().filter(|c| !c.is_token()).last())
        .and_then(|s| match s.kind() {
            K::ExprStmt => s.children().find(|c| !c.is_token()),
            _ => Some(s),
        })
    {
        operands(last, text, &mut out);
    }
    out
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
    for p in decl
        .child(K::Generics)
        .into_iter()
        .flat_map(|g| g.children())
    {
        let Some(name) = p.child(K::Ident) else {
            continue;
        };
        out.push(generic_of(reader, file, p, name));
    }
    where_classes(reader, file, decl, &mut out, outer.len());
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

fn misplaced_some(span: Span) -> Diagnostic {
    Diagnostic::new(
        codes::SOME_TYPE,
        "a `Some` type cannot be written here",
        span,
        "not allowed here",
    )
    .note("a `Some` type may be the type of a function's parameter or result, or of a `let`, or part of one")
    .help("a value whose hidden type is chosen when the program runs is an `Any`")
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
            maybe_local: false,
            copy: false,
            logical: false,
            literal: false,
            bound_nodes: written.iter().map(|b| b.index()).collect(),
            default: generic_default(p).map(|d| d.index()),
            in_contract: false,
            closed: false,
            counts: p.kind() == K::ConstParam
                && p.child(K::PathType)
                    .and_then(last_segment)
                    .and_then(|last| std_name(reader.def(file, last.index())))
                    .is_some_and(|(name, ..)| name == "usize"),
        };
        if p.kind() != K::ConstParam {
            for &bound in &written {
                let question = bound.child(K::Question).is_some();
                if bound.is_type_bound() {
                    generic.kind = GenericKind::Logical;
                }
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
                        } else if std == "Send" && question {
                            generic.maybe_local = true;
                        } else if std == "Copy" {
                            generic.copy = true;
                        } else if std == "Logical" {
                            generic.logical = true;
                        } else if std == "Literal" {
                            generic.literal = true;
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
                    // `Self`, or `Self::Key` or `T::Key`, an associated type:
                    // never a trait, so the parameter is a value of it
                    Some(Def::SelfType | Def::Member) => {
                        generic.kind = GenericKind::Logical;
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

/// Gives each parameter in scope of `decl` the classes that `decl`'s
/// `where` clause asks of it: `where T: Copy` is `T: Copy`. Those asked of
/// an associated type are not a parameter's. A `Copy` type is `Discard`; the
/// parameters from `own` on are `decl`'s, and one of those that is `?Discard`
/// too is an error (`types.class.copy`).
fn where_classes(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    scope: &mut [Generic],
    own: usize,
) {
    for (parameter, bound) in where_class_bounds(reader, file, decl) {
        let asked = scope
            .iter_mut()
            .enumerate()
            .rev()
            .find(|(_, g)| names(parameter, g));
        match (asked, bound) {
            (Some((i, g)), "Copy") => {
                g.copy = true;
                g.maybe_linear &= i >= own;
            }
            (Some((_, g)), "Discard") => g.maybe_linear = false,
            (Some((_, g)), "Send") => g.maybe_local = false,
            _ => {}
        }
    }
}

/// Whether `decl`'s `where` clause asks `class` of its parameter `g`.
pub(crate) fn asked_in_where(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    g: &Generic,
    class: &str,
) -> bool {
    where_class_bounds(reader, file, decl).any(|(parameter, c)| c == class && names(parameter, g))
}

/// Whether `def` is the parameter `g`: one that is declared, or the `Self`
/// of a trait, parameter 0 inside it.
fn names(def: Def, g: &Generic) -> bool {
    match def {
        Def::Local(l) => l.kind == LocalKind::Generic && l.decl == g.decl,
        Def::SelfType => g.decl == u32::MAX && g.name == "Self",
        _ => false,
    }
}

/// The name that a `where` predicate is on, unless it is on a longer type.
pub(crate) fn where_receiver(reader: &Reader<'_>, file: FileId, pred: Node<'_>) -> Option<Def> {
    let path = pred.child(K::PathType)?;
    let mut segments = path.children().filter(|c| c.kind() == K::PathSeg);
    if segments.next().is_none() || segments.next().is_some() {
        return None;
    }
    reader.def(file, last_segment(path)?.index())
}

/// What `decl`'s `where` clause asks of plain names: each with the name of
/// the compiler-known class it has to have.
fn where_class_bounds<'a>(
    reader: &'a Reader<'_>,
    file: FileId,
    decl: Node<'a>,
) -> impl Iterator<Item = (Def, &'static str)> + 'a {
    where_predicates(decl).flat_map(move |pred| {
        let receiver = where_receiver(reader, file, pred);
        pred.child(K::Bounds)
            .into_iter()
            .flat_map(|b| b.children())
            .filter(|b| b.kind() == K::Bound && b.child(K::Question).is_none())
            .filter_map(move |b| {
                let last = b.child(K::PathType).and_then(last_segment)?;
                let (name, _, _) = std_name(reader.def(file, last.index()))?;
                Some((receiver?, name))
            })
    })
}

/// The value of a numeral written as a type argument, `7` in `Right<7>`,
/// `{7}` or `(7)`. A term that only contains one, as `7 + 1`, is not one.
pub(crate) fn numeral_argument(text: &str, arg: Node<'_>) -> Option<u64> {
    let mut at = arg;
    loop {
        match at.kind() {
            K::Int => return at.text(text).replace('_', "").parse().ok(),
            K::Lit => at = at.child(K::Int)?,
            K::Block | K::ExprStmt | K::ParenExpr => {
                let mut parts = at.children().filter(|c| !c.is_token());
                at = parts.next()?;
                if parts.next().is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
}

/// Whether a trait's bounds mark its `Self`, as in `trait T: ?Send`.
fn local_self(reader: &Reader<'_>, file: FileId, decl: Node<'_>) -> bool {
    let bounds = decl.child(K::Bounds).into_iter().flat_map(|b| b.children());
    let mut marked = bounds.filter(|b| b.child(K::Question).is_some());
    marked.any(|b| {
        let last = b.child(K::PathType).and_then(last_segment);
        let def = last.and_then(|t| reader.def(file, t.index()));
        matches!(std_name(def), Some(("Send", _, _)))
    })
}

/// The `Self` of a trait, its parameter 0 inside it, and whether the trait
/// marks it `?Send`.
pub(crate) fn self_generic(local: bool) -> Generic {
    Generic {
        decl: u32::MAX,
        name: "Self".into(),
        kind: GenericKind::Type,
        opaque_index: None,
        maybe_linear: true,
        maybe_local: local,
        copy: false,
        logical: false,
        literal: false,
        bound_nodes: Vec::new(),
        default: None,
        in_contract: false,
        closed: false,
        counts: false,
    }
}

pub(crate) fn generics_of(reader: &Reader<'_>, id: ItemId) -> Vec<Generic> {
    let item = reader.item(id);
    let decl = reader.node(item.file, item.node);
    read_generics(reader, item.file, decl, &[])
}

/// What the class of a struct, enum or union says: `Copy`, `!Discard`,
/// `Logical`, `Phantom`; and where the class is written.
#[derive(Clone, Copy, Default)]
pub(crate) struct DeclaredClass {
    pub copy: bool,
    pub not_discard: bool,
    pub logical: bool,
    /// `#[derive(Phantom)]` (`types.class.phantom`)
    pub phantom: bool,
    /// May be constructed for an omitted contract entry.
    pub ambient: bool,
    /// `#[derive(Drop)]` (`values.drop.derive`)
    pub derives_drop: bool,
    /// `#[derive(Literal)]` (`types.class.literal`)
    pub literal: bool,
    pub span: Option<Span>,
}

pub(crate) fn declared_class(reader: &Reader<'_>, id: ItemId) -> DeclaredClass {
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
    let mut class = DeclaredClass {
        logical: proverb_resolve::package::is_perm_record(decl),
        ..DeclaredClass::default()
    };
    let Some(bounds) = decl.child(K::Bounds) else {
        return class;
    };
    for bound in bounds.children().filter(|b| b.kind() == K::Bound) {
        let bang = bound.child(K::Bang).is_some();
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        let def = last_segment(path).and_then(|n| reader.def(file, n.index()));
        if let Some(Def::Item(id)) = def {
            class.derives_drop |= !bang && reader.is_lang(id, "drop");
            continue;
        }
        match def.and_then(|d| std_name(Some(d))).map(|(name, _, _)| name) {
            Some("Discard") if bang => class.not_discard = true,
            // `!` before any other name is an error (`derive_name`)
            _ if bang => {}
            Some("Copy") => class.copy = true,
            Some("Logical") => class.logical = true,
            Some("Phantom") => class.phantom = true,
            Some("Ambient") => class.ambient = true,
            Some("Literal") => class.literal = true,
            _ => {}
        }
    }
    class.span = Some(bounds.span());
    class
}

/// Whether each entry of the derive list of a declaration says something
/// there: its name (`types.class.derive`), and its arguments
/// (`gen.derive.args`). A derive that generates a type, `Model`, takes
/// `derive(..)`, the derives of the generated type; any other derive takes
/// none.
fn derive_entries(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    if let Some(bounds) = decl.child(K::Bounds) {
        derive_list(reader, file, bounds, diags);
    }
}

/// What is wrong with the name of one entry of a derive list. A list names
/// the classes that a type declares, `!Discard`, and traits to implement.
/// The compiler works out every other class from the parts of the type.
fn derive_name(reader: &Reader<'_>, file: FileId, bound: Node<'_>) -> Option<Diagnostic> {
    let bang = bound.child(K::Bang).is_some();
    let written = bound.children().find(|c| !c.is_token())?;
    let def = last_segment(written).and_then(|n| reader.def(file, n.index()));
    let name = match def {
        // an error has been reported
        Some(Def::Unresolved) => return None,
        // Declaring macros validate their own result category and arguments.
        Some(Def::Item(id)) if !bang && reader.item(id).kind == ItemKind::Macro => return None,
        Some(Def::Item(id)) if reader.item(id).kind == ItemKind::Interface => {
            reader.item(id).name.clone()
        }
        _ => match std_name(def) {
            Some((name, proverb_resolve::names::Standing::Trait, _)) => name.to_string(),
            _ => {
                let written = written.text(reader.text(file));
                return Some(
                    Diagnostic::new(
                        codes::DERIVE_NAME,
                        format!("`{written}` is not a trait, so it cannot be derived"),
                        bound.span(),
                        "not a trait",
                    )
                    .help("name a trait, or remove it"),
                );
            }
        },
    };
    let built_in = matches!(def, Some(Def::Builtin(_)));
    let error = |message: String, label: &str| {
        Diagnostic::new(codes::DERIVE_NAME, message, bound.span(), label)
    };
    match (name.as_str(), bang) {
        ("Discard", true) if built_in => None,
        ("Discard", false) if built_in => Some(
            error(
                "`Discard` cannot be derived".into(),
                "a type has it without saying so",
            )
            .note("a type is `Discard` unless it derives `!Discard`")
            .help("remove `Discard`"),
        ),
        ("Send", true) if built_in => Some(
            error(
                "a type cannot derive `!Send`".into(),
                "does not take `Send` away",
            )
            .note("a type lacks `Send` when one of its parts does, and `std::marker::OneThread` is a part of no size that lacks it")
            .help("give the type a part of the type `std::marker::OneThread`, such as a field `_stays: OneThread`; a type parameter that may stand for such a type is marked `T: ?Send`"),
        ),
        ("Send" | "Closed", _) if built_in => Some(
            error(
                format!("`{name}` cannot be derived"),
                "follows from the parts of the type",
            )
            .note(format!(
                "the compiler works out from the parts of a type whether it is `{name}`"
            ))
            .help("remove it"),
        ),
        (_, true) => Some(
            error(
                format!("a type cannot derive `!{name}`"),
                "only `Discard` takes a `!` here",
            )
            .note(format!(
                "a type is `{name}` only where a declaration says so"
            ))
            .help(format!("remove `!{name}`")),
        ),
        (_, false) => None,
    }
}

/// The entries of one derive list, and of the lists in their arguments.
fn derive_list(
    reader: &Reader<'_>,
    file: FileId,
    list: Node<'_>,
    diags: &mut Vec<(FileId, Diagnostic)>,
) {
    let text = reader.text(file);
    for bound in list.children().filter(|b| b.kind() == K::Bound) {
        if let Some(error) = derive_name(reader, file, bound) {
            diags.push((file, error));
            continue;
        }
        let (Some(path), Some(args)) = (bound.child(K::PathType), bound.child(K::DeriveArgs))
        else {
            continue;
        };
        for arg in args.children().filter(|a| a.kind() == K::DeriveArg) {
            derive_list(reader, file, arg, diags);
        }
        let Some(last) = last_segment(path) else {
            continue;
        };
        let name = last.text(text);
        // Record producers already validated the nested derive list at
        // expansion. Impl producers check their own named options below.
        if let Some(Def::Item(id)) = reader.def(file, last.index()) {
            let item = reader.item(id);
            if item.kind == ItemKind::Macro
                && (declaring::accepts_derives(
                    reader,
                    item.file,
                    reader.node(item.file, item.node),
                ) || declaring::producer(reader, item.file, reader.node(item.file, item.node)))
            {
                continue;
            }
        }
        let generates = matches!(
            reader.def(file, last.index()),
            Some(Def::Item(id)) if reader.is_lang(id, "model")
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
                diags.push((
                    file,
                    Diagnostic::new(
                        codes::DERIVE_ARGUMENT,
                        format!("`{name}` takes `derive(..)`"),
                        arg.span(),
                        "expected a nested derive list",
                    ),
                ));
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

/// The declaration of each part of a function's named result, in order
/// (`u32::MAX` for a part without a name).
pub(crate) fn result_names(decl: Node<'_>) -> Vec<u32> {
    decl.child(K::Ret)
        .and_then(|r| r.child(K::NamedRet))
        .into_iter()
        .flat_map(|named| named.children())
        .filter(|p| p.kind() == K::Param)
        .map(|p| p.child(K::Ident).map_or(u32::MAX, |name| name.index()))
        .collect()
}

/// The modes of a result of several components: a tuple of places when
/// every component is a place (`fn.accessor.one`), borrowed `&mut` only
/// when every component is; otherwise an owned tuple.
fn tuple_of_places(modes: &[Mode]) -> (Mode, Vec<Mode>) {
    if modes.len() > 1 && modes.iter().all(|m| *m != Mode::Val) {
        let mode = if modes.iter().all(|m| *m == Mode::Mut) {
            Mode::Mut
        } else {
            Mode::Shr
        };
        (mode, modes.to_vec())
    } else {
        (Mode::Val, Vec::new())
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

impl Generic {
    pub(crate) fn logical_argument_error(
        &self,
        reader: &Reader<'_>,
        file: FileId,
        node: Node<'_>,
    ) -> Option<Diagnostic> {
        if self.kind != GenericKind::Type
            || !self.logical
            || !written_runtime_type(reader, file, node)
        {
            return None;
        }
        Some(
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("`{}` requires a logical type", self.name),
                node.span(),
                "this is a runtime type argument",
            )
            .help("use a logical type, such as the model of the runtime type"),
        )
    }
}

/// Recognize a runtime type in an explicit argument before lowering
/// erases the distinction between a scalar and its logical image. A
/// projection or alias with no known class is left to type checking.
fn written_runtime_type(reader: &Reader<'_>, file: FileId, n: Node<'_>) -> bool {
    match n.kind() {
        K::TupleType => n.children().any(|c| written_runtime_type(reader, file, c)),
        K::ArrayType | K::SliceType | K::RefType | K::FnType | K::ClosureType => true,
        K::PathType => match last_segment(n).and_then(|tok| reader.def(file, tok.index())) {
            Some(d @ Def::Builtin(i)) => {
                BUILTIN[i as usize].2 == Standing::Type && !logical_std(Some(d))
            }
            Some(Def::Item(id)) => {
                matches!(
                    reader.item(id).kind,
                    ItemKind::Struct | ItemKind::Enum | ItemKind::Union
                ) && !logical_type_node(reader, file, n)
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether a type is a parameter bound `Logical`, written or through a
/// supertrait (`C: Charter`): it stands for a logical type
/// (`types.logical`), so a field of the type is a logical field, as a
/// function's parameter of the type is a logical parameter.
fn logical_param(kind: Kind, generics: &[Generic]) -> bool {
    matches!(kind, Kind::Param(i) if generics.get(i as usize).is_some_and(|g| g.logical))
}

/// Whether the constant `id` is a logical constant: one whose declared
/// type is logical (`const.logical`).
pub(crate) fn logical_const(reader: &Reader<'_>, id: ItemId) -> bool {
    let item = reader.item(id);
    reader
        .node(item.file, item.node)
        .children()
        .find(|c| is_type_node(c.kind()))
        .is_some_and(|t| logical_type_node(reader, item.file, t))
}

/// Whether a type node is logical: a proof, or a name of a logical type.
pub(crate) fn logical_type_node(reader: &Reader<'_>, file: FileId, n: Node<'_>) -> bool {
    match n.kind() {
        K::ProofType => true,
        K::PathType => {
            let Some(last) = last_segment(n) else {
                return false;
            };
            let def = reader.def(file, last.index());
            match def {
                // a model, `ModelOf<T>`, is a logical value (`types.logical.model`)
                Some(Def::Planned(i)) if PLANNED[i as usize].0 == "ModelOf" => true,
                Some(Def::Builtin(_)) | Some(Def::Planned(_)) => {
                    logical_std(def)
                        || std_name(def)
                            .is_some_and(|(_, standing, _)| standing == Standing::Family)
                }
                Some(Def::Item(id)) => {
                    let item = reader.item(id);
                    match item.kind {
                        ItemKind::Perm | ItemKind::Prop => true,
                        ItemKind::Struct | ItemKind::Enum => declared_class(reader, id).logical,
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
#[cfg(test)]
pub(crate) fn collect(resolved: &Resolved, threads: usize, target: proverb_target::Target) -> Sigs {
    collect_library(resolved, threads, target).0
}

/// Fresh jobs only. Never copy these across revisions or serialize them
/// as part of the signature table.
pub(crate) type Producers = FastMap<usize, crate::check::FnResult>;

pub(crate) fn collect_library(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
) -> (Sigs, Producers) {
    let identities =
        std::sync::Arc::new(crate::identity::Identities::new(&resolved.world, threads));
    let (sigs, _, _, producers) =
        collect_with_cache(resolved, identities, threads, target, None, None, None);
    (sigs, producers)
}

pub(crate) fn code_signature(
    interner: &crate::ty::Interner,
    f: &FnSig,
    stages: &[Option<ItemId>],
    result: Option<ItemId>,
) -> bool {
    let is_code = |ty| crate::templates::contains_code(interner, ty, stages);
    is_code(f.ret)
        || matches!(interner.global_kind(f.ret), Kind::Adt(id, parts) if Some(id)==result && interner.global_list(parts).iter().any(|&part| is_code(part)))
        || f.params.iter().any(|p| is_code(p.ty))
}

/// The signatures of every file, each reused from `cache` where it can be.
/// With a `prefix` of the files collected alone, as the standard library's
/// are, the program's files are merged after its signatures, which are not
/// collected again.
pub(crate) fn collect_with_cache(
    resolved: &Resolved,
    identities: std::sync::Arc<crate::identity::Identities>,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn SourceCache, &Revisions, bool)>,
    prefix: Option<&Merged>,
    resident: Option<&mut crate::replay::ResidentBodies>,
) -> (Sigs, Reuse, Vec<FileId>, Producers) {
    let (mut sigs, reuse, differs, macros) =
        collect_merged(resolved, threads, target, cache, prefix, resident);
    sigs.identities = identities;
    // Only the merged table knows the final FnIds. Resolution already
    // associates top-level and foreign declarations with items. Methods
    // and block locals have no item at their declaration node.
    // A library-only check requests the producer bodies themselves.
    // Recover their source roles from the signatures, even for a loaded
    // prefix whose portable program has replaced these transient maps.
    let first = if resolved.world.client_package().is_none() {
        sigs.library_templates = Default::default();
        0
    } else {
        prefix.map_or(0, |p| p.sigs.fns.len())
    };
    let code = resolved.world.lang_item("macros.expr");
    let array = resolved.world.lang_item("macros.const_array");
    let error = resolved.world.lang_item("macros.error");
    let erased = resolved.world.lang_item("macros.any");
    let result = resolved.world.lang_item("result");
    let stages = resolved.code_stages();
    // The standard intrinsic supplies a signature only. It is neither an
    // entry nor a source helper to recheck in each user's program.
    let concat = resolved.world.lang_item("macros.concat");
    for (i, f) in sigs.fns.indexed_from(first) {
        if let Some(item) = sigs.identities.item_at(f.file, f.node) {
            sigs.fn_of_item.insert(item, FnId(i as u32));
            let entry = resolved.world.item(item).kind == ItemKind::Macro;
            if entry {
                sigs.macro_fns.push(i);
                let output = crate::templates::result_payload(&resolved.world, &sigs, f.ret)
                    .unwrap_or(f.ret);
                if resolved.world.record_input(f.file, f.node)
                    || matches!(sigs.interner.global_kind(output), Kind::Adt(id, _) if resolved.world.is_lang(id, "macros.impl"))
                {
                    sigs.macro_code
                        .insert((f.file.0, f.node), crate::templates::Code::Helper);
                    continue;
                }
            }
            let Some(expr) = code else { continue };
            if Some(item) == concat {
                continue;
            }
            if !entry && !code_signature(&sigs.interner, f, &stages, result) {
                continue;
            }
            let own = if entry {
                // Index projection makes T and Expr<T> indistinguishable
                // in a caller signature. Recover the distinction even when
                // reusing the signature, from this revision's type nodes.
                let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
                let constants: Vec<_> = decl
                    .child(K::Params)
                    .into_iter()
                    .flat_map(|ps| ps.children())
                    .filter(|p| p.kind() == K::Param)
                    .filter_map(|p| {
                        let t = p.children().find(|t| is_type_node(t.kind()))?;
                        if p.child(K::DotDot).is_some()
                            && let Some(element) = last_args(t)
                                .and_then(|args| args.children().find(|t| is_type_node(t.kind())))
                        {
                            return Some(element);
                        }
                        Some(t)
                    })
                    .zip(&f.params)
                    .enumerate()
                    .filter_map(|(i, (ty, p))| {
                        let constant = match sigs.interner.global_kind(p.ty) {
                            Kind::Tuple(_) => ty.kind() == K::TupleType,
                            Kind::Bool | Kind::Int(_) | Kind::Char | Kind::Str => {
                                last_args(ty).is_none()
                            }
                            _ => false,
                        };
                        constant.then_some(i)
                    })
                    .collect();
                let rest = decl.child(K::Params).and_then(|ps| {
                    ps.children()
                        .filter(|p| p.kind() == K::Param)
                        .position(|p| p.child(K::DotDot).is_some())
                });
                let options = decl
                    .child(K::Params)
                    .and_then(|ps| ps.children().filter(|p| p.kind() == K::Param).last())
                    .filter(|p| p.child(K::DotDot).is_none())
                    .and_then(|p| p.children().find(|t| is_type_node(t.kind())))
                    .filter(|ty| last_args(*ty).is_none())
                    .and_then(|_| {
                        let Kind::Adt(id, _) = sigs.interner.global_kind(f.params.last()?.ty)
                        else {
                            return None;
                        };
                        (Some(id) != erased).then_some(id)
                    });
                let mut ret = {
                    let args = sigs.interner.mk_list(&[f.ret]);
                    sigs.interner.mk(Kind::Adt(expr, args))
                };
                let fallible = decl.child(K::Ret)
                    .and_then(|r| r.children().find(|t| is_type_node(t.kind())))
                    .and_then(last_segment)
                    .is_some_and(|n| matches!(resolved.files[f.file.0 as usize].uses.within(n.index()..n.end_index()).first(),
                      Some(u) if matches!(u.def,Def::Item(id) if Some(id)==result)));
                if let (true, Some(result), Some(error)) = (fallible, result, error) {
                    let empty = sigs.interner.mk_list(&[]);
                    let err = sigs.interner.mk(Kind::Adt(error, empty));
                    let args = sigs.interner.mk_list(&[ret, err]);
                    ret = sigs.interner.mk(Kind::Adt(result, args));
                }
                let opaque = f.params.iter().any(|p| matches!(sigs.interner.global_kind(p.ty), Kind::Adt(id, _) if Some(id)==erased));
                let name = resolved.world.lang_item("macros.name").map(|id| {
                    let args = sigs.interner.mk_list(&[]);
                    sigs.interner.mk(Kind::Adt(id, args))
                });
                let wrap = |interner: &mut crate::ty::Interner, id, ty| {
                    let args = interner.mk_list(&[ty]);
                    interner.mk(Kind::Adt(id, args))
                };
                crate::templates::Code::Entry {
                    opaque,
                    rest,
                    options,
                    ret,
                    fallible,
                    params: f
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, p)| {
                            let element = if let Some(name) = name
                                && constants.binary_search(&i).is_ok()
                                && matches!(sigs.interner.global_kind(p.ty), Kind::Str)
                            {
                                name
                            } else if constants.binary_search(&i).is_ok()
                                || (options.is_some() && i + 1 == f.params.len())
                            {
                                p.ty
                            } else {
                                wrap(&mut sigs.interner, expr, p.ty)
                            };
                            if rest == Some(i)
                                && let Some(array) = array
                            {
                                wrap(&mut sigs.interner, array, element)
                            } else {
                                element
                            }
                        })
                        .collect(),
                    constants,
                }
            } else {
                sigs.macro_fns.push(i);
                sigs.code_helpers.insert(item);
                crate::templates::Code::Helper
            };
            sigs.macro_code.insert((f.file.0, f.node), own);
        } else if f.receiver.is_some() && {
            let file = resolved.world.file(f.file);
            proverb_resolve::macro_code::guest_declaration(
                &file.text,
                file.parsed.tree.node(f.node),
            )
        } {
            sigs.macro_fns.push(i);
            sigs.macro_code
                .insert((f.file.0, f.node), crate::templates::Code::Helper);
        }
    }
    crate::queries::macro_evidence(&mut sigs);
    let mut producers = Producers::default();
    (
        finish(sigs, resolved, &macros, &mut producers),
        reuse,
        differs,
        producers,
    )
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
    pub(crate) fn signatures(&self) -> &Sigs {
        &self.sigs
    }
    /// `sigs`, of every file of `resolved`, through those passes.
    pub(crate) fn done(mut sigs: Sigs, resolved: &Resolved) -> Merged {
        let files = resolved.world.files.len();
        sigs.done_files = files as u32;
        sigs.done_fns = sigs.fns.len();
        sigs.done_impls = sigs.impls.unrecorded().len();
        sigs.fns.freeze();
        sigs.impls.freeze();
        // what the passes' queries met: a program's are its own
        sigs.solver = Default::default();
        Merged { sigs, files }
    }
}

fn collect_merged(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn SourceCache, &Revisions, bool)>,
    prefix: Option<&Merged>,
    mut resident: Option<&mut crate::replay::ResidentBodies>,
) -> (Sigs, Reuse, Vec<FileId>, Vec<ItemId>) {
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
        .filter(|(_, i)| i.kind == ItemKind::Type)
        .map(|(id, i)| (id, (i.file, i.node)))
        .collect();
    let mut items_of: Vec<Vec<ItemId>> = vec![Vec::new(); world.files.len()];
    let mut macros = Vec::new();
    for (id, item) in world.items.iter() {
        if item.kind == ItemKind::Macro && item.file.0 as usize >= done {
            macros.push(id);
        }
        items_of[item.file.0 as usize].push(id);
    }
    // runs of files, a few for each thread, so that each run is worth an
    // interner of its own. How the files are cut into runs does not change
    // the merged signatures: `merge` imports them file by file.
    let threads = proverb_work::workers(threads);
    let todo = world.files.len() - done;
    let runs = (threads * 4).min(todo).max(1);
    let per = if cache.is_some() {
        1
    } else {
        todo.div_ceil(runs).max(1)
    };
    // what collecting a file may record reads no signatures
    let empty = Sigs {
        target,
        ..Default::default()
    };
    let current = cache.map(|(_, revisions, _)| {
        crate::keys::Current::new(
            resolved,
            revisions,
            &empty,
            [0; 32],
            false,
            Default::default(),
        )
    });
    let verify = cache.is_some_and(|(_, _, verify)| verify);
    let cache = cache.map(|(cache, _, _)| cache);
    let parts = proverb_resolve::in_parallel(todo.div_ceil(per), threads, |r| {
        let start = done + r * per;
        let end = (start + per).min(world.files.len());
        // Array lengths and pointer-sized discriminants are checked while
        // collecting individual files, before their signatures are merged.
        let mut sigs = Sigs {
            target,
            short_heads: heads.clone(),
            ..Default::default()
        };
        // with a cache, each run is one file (`per` is 1), filed by the
        // file's signature inputs and what collecting it read (RFC 0056)
        if let Some((cache, current)) = cache.zip(current.as_ref()) {
            let file = FileId(start as u32);
            let shard = crate::replay::Shard::new(current, file);
            if let Some((mut previous, saved)) = shard.lookup(cache)
                && previous.target == target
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
                return (previous, true, differs, saved);
            }
            let ((), deps) = crate::record::scoped(|| {
                collect_file(&mut sigs, resolved, &aliases, &items_of[start], file);
            });
            let saved = if sigs.diags.is_empty() {
                shard.store(cache, &sigs, &deps)
            } else {
                None
            };
            check_class_arguments(&mut sigs, &Reader::new(resolved), file);
            return (sigs, false, false, saved);
        }
        for (i, items) in items_of.iter().enumerate().skip(start).take(per) {
            collect_file(&mut sigs, resolved, &aliases, items, FileId(i as u32));
        }
        for index in start..end {
            check_class_arguments(&mut sigs, &Reader::new(resolved), FileId(index as u32));
        }
        (sigs, false, false, None)
    });
    let mut reuse = Reuse::default();
    let mut differs = Vec::new();
    let sigs = merge(
        prefix.map(|p| p.sigs.clone()).unwrap_or_default(),
        parts
            .into_iter()
            .enumerate()
            .map(|(i, (sigs, hit, differ, saved))| {
                if !differ && let (Some(next), Some(shard)) = (resident.as_deref_mut(), saved) {
                    let file = FileId((done + i) as u32);
                    if cache
                        .and_then(|c| c.resident())
                        .and_then(|r| r.signatures.get(&file))
                        .is_some_and(|old| std::sync::Arc::ptr_eq(old, &shard))
                    {
                        next.signature_hits += 1;
                    }
                    next.signatures.insert(file, shard);
                }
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
    sigs.target = target;
    sigs.short_heads = heads;
    (sigs, reuse, differs, macros)
}

/// What is derived from the merged signatures of every file.
fn finish(
    mut sigs: Sigs,
    resolved: &Resolved,
    macros: &[ItemId],
    producers: &mut Producers,
) -> Sigs {
    // module specs: restating `impl` blocks join their declared `impl`s
    if crate::specs::fold(&mut sigs, resolved) {
        index_impls(&mut sigs);
    }
    // A declaring method's contract can use the model of its abstract
    // receiver. Establish the same projection identity as a loaded prefix.
    sigs.model_trait = resolved.world.lang_item("model");
    if !macros.is_empty() || !sigs.code_helpers.is_empty() || !sigs.registered_derives.is_empty() {
        let first = sigs.fns.len() as u32;
        declaring::prepare(&Reader::new(resolved), &mut sigs, macros, producers);
        sigs.declaring_methods = first..sigs.fns.len() as u32;
        if let Some(g) = &sigs.generated {
            sigs.diags.extend(g.postponed.iter().cloned());
        }
    }
    // The trait and implementation can come from independent shards.
    // Instantiate after folding module specs, before any body projection,
    // query or export. A written definition always wins, even if malformed.
    inherit_values(&mut sigs);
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
            target: sigs.target,
            interner: &mut sigs.interner,
            file,
            generics: &[],
            scoped_indices: None,
            value_params: Vec::new(),
            body_locals: false,
            field_params: Vec::new(),
            components: Vec::new(),
            own_indices: Vec::new(),
            keep_own_indices: false,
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
        };
        let target = lower.ty(target);
        sigs.foreign_aliases.insert(id, target);
    }
    sigs.drop_trait = resolved.world.lang_item("drop");
    crate::dropping::derive(&mut sigs, resolved);
    inherit_bounds(&mut sigs, resolved);
    sigs.typed_trait = resolved.world.lang_item("typed");
    sigs.one_thread = resolved.world.lang_item("one_thread");
    runtime_parameters_in_logic(&mut sigs, resolved);
    sigs.list_adt = resolved.world.lang_item("list");
    sigs.foreign_adt = resolved.world.lang_item("foreign");
    sigs.box_adt = resolved.world.lang_item("box");
    sigs.unreachable = resolved.world.lang_item("unreachable");
    sigs
}

/// The associated types that an implementation has by its trait's defaults.
pub(crate) fn inherit_values(sigs: &mut Sigs) {
    for i in sigs.pending_impls() {
        let imp = &sigs.impls.unrecorded()[i];
        let Some((Def::Item(id), _)) = &imp.interface else {
            continue;
        };
        let (Some(tr), Some(args)) = (sigs.traits.get(id), &imp.interface_args) else {
            continue;
        };
        if !tr.ordinary_parameters() || args.len() != tr.generics.len() {
            continue;
        }
        let mut head = Vec::new();
        let mut inherited = Vec::new();
        for a in &tr.associated {
            let Some(value) = a.value else { continue };
            if a.logical || a.indexed || imp.associated.iter().any(|own| own.name == a.name) {
                continue;
            }
            if head.is_empty() {
                head.push(imp.self_ty);
                head.extend_from_slice(args);
            }
            inherited.push((a.name.clone(), sigs.interner.subst(value, &head)));
        }
        if !inherited.is_empty() {
            sigs.impls[i].inherited.extend(inherited);
        }
    }
}

/// Whether the implementations of `interface` have a witness: it has a logic
/// member, or a bound on a trait whose implementations do. `found` holds the
/// traits already asked about.
fn has_witness(sigs: &Sigs, interface: ItemId, found: &mut FastMap<ItemId, bool>) -> bool {
    if let Some(&known) = found.get(&interface) {
        return known;
    }
    // a trait that needs itself adds nothing
    found.insert(interface, false);
    let known = sigs.traits.get(&interface).is_some_and(|tr| {
        let logic = |m: &FnId| sigs.fns.original(m.0 as usize).is_some_and(|f| f.logic);
        tr.methods.iter().any(logic)
            || (tr.bounds.iter()).any(|b| has_witness(sigs, b.interface, found))
    });
    found.insert(interface, known);
    known
}

/// The bounds that a logic definition has by the supertraits of its own.
///
/// Such a definition is a kernel term, closed or, for an implementation's
/// logic member, open over the implementation's parameters, which its
/// witness is too. Unlike a runtime body it has no Core scope to supply the
/// dictionaries of supertraits. Make simple inherited bounds explicit here,
/// after merging shards, so calls and definitions agree on the binders: for
/// a standalone logic fn, and for an implementation with a witness, its
/// bounds and its members' alike (`core.check.trait`). The witness of an
/// implementation without logic members holds those of its trait's
/// supertraits: `Eq for Option<T>` that of `ModelOf<Option<T>>: Equiv`.
pub(crate) fn inherit_bounds(sigs: &mut Sigs, resolved: &Resolved) {
    let model = resolved.world.lang_item("model");
    let mut logical_impls = std::collections::BTreeSet::new();
    for i in sigs.pending_ids() {
        let f = sigs.fns.original_mut(i).expect("a client's function");
        if f.logic {
            logical_impls.extend(f.owner);
            if f.trait_owner.is_none() {
                explicit_supers(&mut sigs.interner, &sigs.traits, model, &mut f.bounds);
            }
        }
    }
    let mut witnessed = FastMap::default();
    for i in sigs.pending_impls() {
        let imp = &sigs.impls.unrecorded()[i];
        if !imp.bounds.is_empty()
            && let Some(head) = imp.application()
            && has_witness(sigs, head.interface, &mut witnessed)
        {
            logical_impls.insert(ImplId(i as u32));
        }
    }
    // for each with bounds made explicit, how many are written, and all
    let mut explicit = FastMap::default();
    for id in logical_impls {
        let mut bounds = sigs.impls.unrecorded()[id.0 as usize].bounds.clone();
        let written = bounds.len();
        explicit_supers(&mut sigs.interner, &sigs.traits, model, &mut bounds);
        if bounds.len() != written {
            sigs.impls[id.0 as usize].bounds = bounds.clone();
            explicit.insert(id, (written, bounds));
        }
    }
    if explicit.is_empty() {
        return;
    }
    // An implementation and its members are pending together.
    for i in sigs.pending_ids() {
        let f = sigs.fns.original_mut(i).expect("a client's function");
        if f.logic && f.trait_owner.is_none() {
            continue;
        }
        if let Some((written, bounds)) = f.owner.and_then(|imp| explicit.get(&imp)) {
            // a runtime member's come first in its own
            f.bounds.splice(..*written, bounds.iter().cloned());
        }
    }
}

/// `bounds` with, after each bound on a type parameter or an associated
/// type, the supertraits of its trait at that type and the bound's
/// arguments, transitively, each once.
pub(crate) fn explicit_supers(
    interner: &mut impl Store,
    traits: &crate::record::ItemTable<TraitSig>,
    model: Option<ItemId>,
    bounds: &mut Vec<TraitApplication>,
) {
    let mut i = 0;
    while i < bounds.len() {
        let b = &bounds[i];
        i += 1;
        let receiver = b.receiver;
        if !matches!(
            interner.kind(receiver),
            Kind::Param(_) | Kind::Associated(..)
        ) {
            continue;
        }
        let Some(tr) = traits.get(&b.interface) else {
            continue;
        };
        // the trait's own parameters: `Self`, then its arguments
        let args: Vec<Ty> = std::iter::once(receiver)
            .chain(b.arguments.iter().copied())
            .collect();
        for parent in &tr.bounds {
            if !matches!(interner.kind(parent.receiver), Kind::Param(0))
                || Some(parent.interface) == model
            {
                continue;
            }
            let bound = parent.instantiate(interner, &args);
            if !bounds.contains(&bound) {
                bounds.insert(i, bound);
            }
        }
    }
}

const LOGIC_RECEIVER_HELP: &str =
    "write `self: ModelOf<Self>` for the model or `self: Snap<Self>` for the snapshot";

// Only the trait or impl header can authorize a bare receiver. Method
// bounds do not establish this property for the declaring type.
fn logical_receiver(sigs: &Sigs, f: &FnSig, ty: Ty) -> bool {
    if f.trait_owner.is_some() {
        return f.generics.first().is_some_and(|g| g.logical);
    }
    match sigs.interner.global_kind(ty) {
        Kind::Param(i) => f.owner.is_some_and(|id| {
            let imp = &sigs.impls[id.0 as usize];
            imp.generics.get(i as usize).is_some_and(|g| g.logical)
                || imp.bounds.iter().any(|b| {
                    b.receiver == ty
                        && sigs
                            .traits
                            .get(&b.interface)
                            .and_then(|tr| tr.generics.first())
                            .is_some_and(|g| g.logical)
                })
        }),
        Kind::Tuple(xs) => sigs
            .interner
            .global_list(xs)
            .iter()
            .all(|&t| logical_receiver(sigs, f, t)),
        k => sigs.logical_value(k),
    }
}

// Compare the resolved forms so that aliases work. Snap<bool> reduces
// to bool, and a static handle observes the value it leads to.
fn written_logic_receiver(sigs: &Sigs, ty: Ty, written: Ty) -> bool {
    let store = &sigs.interner;
    let kind = store.global_kind(written);
    if let Kind::Associated(tr, _, args, _) = kind {
        return Some(tr) == sigs.model_trait && store.global_list(args) == [ty];
    }
    let mut target = ty;
    while let Kind::Std(Std::Static, args) = store.global_kind(target) {
        target = store.global_list(args)[0];
    }
    match kind {
        Kind::Std(Std::Snap, args) => store.global_list(args) == [target],
        Kind::Unknown | Kind::Error => true,
        _ => written == target && (kind == Kind::Bool || sigs.logical_value(kind)),
    }
}

/// A logical signature names a run-time type parameter only through its
/// model (`types.logical.model`): a by-value parameter or result whose
/// type is the parameter itself, or a logical type built from it, needs
/// the parameter to be `Logical`. A borrowed parameter is a place, read
/// through its model or snapshot where it is used (`logic.capture`).
pub(crate) fn runtime_parameters_in_logic(sigs: &mut Sigs, resolved: &Resolved) {
    let mut receivers = Vec::new();
    let mut found = Vec::new();
    for f in sigs.pending_functions().filter(|f| f.logic) {
        let logical = |i: u32| -> bool {
            let Some(g) = f.generics.get(i as usize) else {
                return true;
            };
            g.kind != GenericKind::Type
                || g.logical
                || f.bounds.iter().any(|b| {
                    matches!(sigs.interner.global_kind(b.receiver), Kind::Param(p) if p == i)
                        && sigs
                            .traits
                            .get(&b.interface)
                            .and_then(|t| t.generics.first())
                            .is_some_and(|s| s.logical)
                })
        };
        // Check after inheriting the header bounds, including Logical
        // reached through supertraits. Generated functions have no self token.
        if let Some((Mode::Val, token)) = f.receiver
            && let Some(ty) = f.self_ty
            && !f
                .written_receiver
                .is_some_and(|r| written_logic_receiver(sigs, ty, r))
            && !logical_receiver(sigs, f, ty)
        {
            let at = resolved.world.file(f.file).parsed.tree.node(token);
            if at.kind() == K::SelfLower
                && at.parent().is_some_and(|p| p.child(K::RefType).is_none())
            {
                receivers.push((f.file, at.span(), f.written_receiver.is_some()));
            }
        }
        let written = f
            .params
            .iter()
            .filter(|p| p.mode == Mode::Val)
            .map(|p| (p.ty, p.span))
            .chain(f.ret_span.map(|s| (f.ret, s)));
        let mut reported = Vec::new();
        for (ty, span) in written {
            // one error for each parameter of a declaration
            if let Some(i) = bare_parameter(sigs, ty, &logical)
                && !reported.contains(&i)
            {
                reported.push(i);
                found.push((f.file, f.generics[i as usize].name.clone(), span));
            }
        }
    }
    for (file, span, written) in receivers {
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::LOGIC_REFERENCE,
                "write the receiver type of this logic fn",
                span,
                if written {
                    "this receiver must be the model or snapshot of `Self`"
                } else {
                    "bare `self` requires a logical type"
                },
            )
            .help(LOGIC_RECEIVER_HELP),
        ));
    }
    for (file, name, span) in found {
        sigs.diags.push((
            file,
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("`{name}` is a run-time type parameter in a logical signature"),
                span,
                format!("logic sees `{name}` only through its model"),
            )
            .help(format!(
                "write `ModelOf<{name}>`, or require `{name}: Logical` if it is a logical type"
            )),
        ));
    }
}

/// The first run-time type parameter reached through logical type
/// constructors only: tuples, logical functions and logical structs and
/// enums. A model, a snapshot, a borrow or a run-time type stops the walk.
fn bare_parameter(sigs: &Sigs, ty: Ty, logical: &impl Fn(u32) -> bool) -> Option<u32> {
    match sigs.interner.global_kind(ty) {
        Kind::Param(i) => (!logical(i)).then_some(i),
        Kind::Tuple(items) => sigs
            .interner
            .global_list(items)
            .iter()
            .find_map(|&t| bare_parameter(sigs, t, logical)),
        Kind::Arrow(a, b) => {
            bare_parameter(sigs, a, logical).or_else(|| bare_parameter(sigs, b, logical))
        }
        Kind::Adt(id, args) if sigs.adts.get(&id).is_some_and(|d| d.logical) => sigs
            .interner
            .global_list(args)
            .iter()
            .find_map(|&t| bare_parameter(sigs, t, logical)),
        _ => None,
    }
}

fn check_class_arguments(sigs: &mut Sigs, reader: &Reader<'_>, file_id: FileId) {
    class_arguments(sigs, reader, file_id, reader.tree(file_id).root());
}

fn class_arguments(sigs: &mut Sigs, reader: &Reader<'_>, file_id: FileId, within: Node<'_>) {
    // Classes have no arguments. Do this once per written bound, before any
    // source bound becomes a Copy/Discard flag shared by member signatures.
    for bound in within.subtree().filter(|n| n.kind() == K::Bound) {
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        let class = last_segment(path)
            .and_then(|t| reader.def(file_id, t.index()))
            .and_then(|d| std_name(Some(d)));
        if matches!(class, Some(("DerivedModel", _, _))) {
            // An erased bound is safe only where we check the receiver
            // at every application. Other calls need dictionary support.
            if !declaring::model_subject(reader, file_id, bound)
                || bound.child(K::Bang).is_some()
                || bound.child(K::Question).is_some()
            {
                sigs.diags.push((
                    file_id,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "`DerivedModel` requires a declaring macro subject",
                        bound.span(),
                        "only the structural model of a derive subject supplies this class",
                    ),
                ));
            }
        }
        if matches!(class, Some(("Ambient", _, _))) {
            // A generic bound would need a constructor dictionary at
            // the call. Never silently drop such a requirement.
            let derive = reader
                .tree(file_id)
                .root()
                .children()
                .filter(|d| matches!(d.kind(), K::StructItem | K::EnumItem | K::UnionItem))
                .filter_map(|d| d.child(K::Bounds))
                .any(|bs| bs.children().any(|b| b.index() == bound.index()));
            if !derive || bound.child(K::Bang).is_some() || bound.child(K::Question).is_some() {
                sigs.diags.push((
                    file_id,
                    Diagnostic::new(
                        codes::INVALID_AMBIENT,
                        "`Ambient` can only be derived",
                        bound.span(),
                        "use `#[derive(Ambient)]` on a public empty struct",
                    ),
                ));
            }
        }
        if !matches!(
            class,
            Some((
                "Copy" | "Discard" | "Send" | "Ambient" | "DerivedModel",
                _,
                _
            ))
        ) {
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
        target: sigs.target,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
        target: sigs.target,
        interner: &mut sigs.interner,
        file,
        generics: &[],
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    for &id in items {
        data(&reader, sigs, aliases, id);
    }
    for &id in items {
        interface_names(&reader, sigs, id);
    }
    for &id in items {
        interface(&reader, sigs, aliases, id);
    }
    for &id in items {
        value(&reader, sigs, aliases, id);
    }
    for &id in items {
        proposition(&reader, sigs, aliases, id);
    }

    // functions at the top of a file, those of C headers, and those of
    // `impl` blocks
    let root = reader.tree(file_id).root();
    for top in root.children() {
        let decls: Vec<Node<'_>> = match top.kind() {
            K::TypeItem => {
                // Alias bodies otherwise lower only on demand.
                let tree = reader.tree(file_id);
                for i in top.index()..top.end_index() {
                    let node = tree.node(i);
                    if is_some_type(&reader, file_id, node) {
                        sigs.diags.push((file_id, misplaced_some(node.span())));
                    }
                }
                continue;
            }
            K::MacroItem
                if declaring::entry(&reader, file_id, top)
                    && !declaring::producer(&reader, file_id, top) =>
            {
                continue;
            }
            K::MacroItem if collect_non_expression_macro(&reader, sigs, file_id, top) => continue,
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
            function(
                &reader,
                sigs,
                aliases,
                file_id,
                decl,
                &[],
                None,
                None,
                None,
                None,
            );
        }
    }
    // Resolution already visits block-local declarations. Reuse its index
    // instead of walking every expression in every body a second time.
    for &node in &resolved.files[file_id.0 as usize].local_functions {
        let decl = reader.node(file_id, node);
        let f = function(
            &reader,
            sigs,
            aliases,
            file_id,
            decl,
            &[],
            None,
            None,
            None,
            None,
        );
        if let Some(name) = decl.child(K::Ident) {
            sigs.local_fns.insert((file_id, name.index()), f);
        }
    }
}

/// Assign the next tag in the mathematical integers before converting to
/// bits. In particular, the successor of the largest value does not wrap.
fn variant_tags(
    decl: Node<'_>,
    text: &str,
    tag: Option<IntTy>,
    target: proverb_target::Target,
) -> Result<Vec<u64>, Box<Diagnostic>> {
    let mut values = Vec::new();
    let mut used = FastMap::default();
    let mut next = 0i128;
    for variant in decl
        .child(K::VariantList)
        .into_iter()
        .flat_map(|vs| vs.children())
        .filter(|v| v.kind() == K::Variant)
    {
        let written = variant.child(K::Int);
        if decl.kind() == K::UnionItem
            && let Some(n) = written
        {
            return Err(Box::new(
                Diagnostic::new(
                    codes::VARIANT_TAG,
                    "a union stores no tag",
                    n.span(),
                    "a tag on a union variant",
                )
                .help("leave out the tag or use an enum with an integer representation"),
            ));
        }
        let Some(tag) = tag else {
            if let Some(n) = written {
                return Err(Box::new(
                    Diagnostic::new(
                        codes::VARIANT_TAG,
                        "a tag needs an enum with an integer `repr`",
                        n.span(),
                        "no integer tag here",
                    )
                    .help("leave out the tag or give the enum an integer representation"),
                ));
            }
            continue;
        };
        let bits = tag.bits(target);
        let limit = 1i128 << (bits - u32::from(tag.signed()));
        let min = if tag.signed() { -limit } else { 0 };
        let at = written.unwrap_or(variant).span();
        let value = match written {
            None => Some(next),
            Some(n) => crate::check::int_value(n.text(text)).and_then(|(n, suffix)| {
                if suffix.is_some_and(|s| s != crate::check::Suffix::Int(tag)) {
                    return None;
                }
                let n = i128::try_from(n).ok()?;
                Some(if variant.child(K::Minus).is_some() {
                    -n
                } else {
                    n
                })
            }),
        };
        let Some(value) = value.filter(|n| (min..limit).contains(n)) else {
            return Err(Box::new(
                Diagnostic::new(
                    codes::VARIANT_TAG,
                    format!("this tag does not fit `{}`", tag.name()),
                    at,
                    value.map_or_else(
                        || "outside the tag type".to_owned(),
                        |n| {
                            let article = if tag.signed() { "an" } else { "a" };
                            format!("{n} is not {article} `{}`", tag.name())
                        },
                    ),
                )
                .help(format!("choose a tag from {min} to {}", limit - 1)),
            ));
        };
        let name = variant.child(K::Ident).map_or("?", |n| n.text(text));
        if let Some((earlier, first)) = used.insert(value, (at, name)) {
            return Err(Box::new(
                Diagnostic::new(
                    codes::VARIANT_TAG,
                    format!("two variants have the tag {value}"),
                    at,
                    format!("`{name}` has the tag {value}, as `{first}` has"),
                )
                .also(earlier, "the first variant with this tag")
                .help("give the second variant a different tag"),
            ));
        }
        next = value + 1;
        values.push(value.rem_euclid(1i128 << bits) as u64);
    }
    Ok(values)
}

/// A struct, enum or union.
fn data(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    id: ItemId,
) {
    let world = &reader.unrecorded().world;
    let item = world.item(id);
    let kind = match item.kind {
        ItemKind::Struct => AdtKind::Struct,
        ItemKind::Enum => AdtKind::Enum,
        ItemKind::Union => AdtKind::Union,
        _ => return,
    };
    let file = item.file;
    let tree = reader.tree(file);
    let text = reader.text(file);
    let decl = tree.node(item.node);
    let generics = read_generics(reader, file, decl, &[]);
    let DeclaredClass {
        copy,
        not_discard,
        logical,
        phantom,
        ambient,
        derives_drop,
        literal,
        span: class_span,
    } = declared_class(reader, id);
    let (class_file, class_node) = world.attributed(id);
    let class_decl = reader.node(class_file, class_node);
    derive_entries(reader, class_file, class_decl, &mut sigs.diags);
    let align = proverb_syntax::declared_align(class_decl);
    let class_text = reader.text(class_file);
    let declared_tag = proverb_syntax::declared_tag(class_decl, class_text);
    let tag = declared_tag.and_then(|(t, _)| IntTy::from_name(t.text(class_text)));
    let c_payload = declared_tag.is_some_and(|(_, c)| c);
    let tag_values = if kind == AdtKind::Struct {
        Vec::new()
    } else {
        variant_tags(decl, text, tag, sigs.target).unwrap_or_else(|d| {
            sigs.diags.push((file, *d));
            vec![]
        })
    };
    let fixed_repr = proverb_syntax::fixed_repr(class_decl, class_text).map(|name| {
        (
            class_file,
            name.span(),
            name.text(class_text) == "transparent",
        )
    });
    let spec_generics = (align.is_some() && class_file != file)
        .then(|| read_generics(reader, class_file, class_decl, &[]));
    let args: Vec<Ty> = (0..generics.len() as u32)
        .map(|i| sigs.interner.mk(Kind::Param(i)))
        .collect();
    let l = sigs.interner.mk_list(&args);
    let self_ty = sigs.interner.mk(Kind::Adt(id, l));
    let mut lower = Lower {
        some: SomeAt::No,
        heads: &sigs.short_heads,
        reader,
        target: sigs.target,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    };
    let logical_tys = logical_tys(&mut lower, file, &generics);
    let mut fields = Vec::new();
    let mut variants = Vec::new();
    let mut payload_bytes = false;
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
                    let tnode = tnode.unparenthesized_type();
                    let ty = lower.ty(tnode);
                    let logical = logical_type_node(lower.reader, file, tnode)
                        || logical_param(lower.interner.kind(ty), &generics);
                    fields.push(FieldSig {
                        name: name.text(text).to_string(),
                        ty,
                        vis: reader
                            .unrecorded()
                            .world
                            .visibility_of(file, f)
                            .min(item.vis),
                        span: name.span(),
                        logical,
                        proof: tnode.kind() == K::ProofType,
                    });
                    // later fields may take it as a logical type
                    // argument (`types.param.index`)
                    lower.field_params.push(name.index());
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
                    let tnode = tnode.unparenthesized_type();
                    let ty = lower.ty(tnode);
                    let logical = logical_type_node(lower.reader, file, tnode)
                        || logical_param(lower.interner.kind(ty), &generics);
                    fields.push(FieldSig {
                        name: i.to_string(),
                        ty,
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
                            .map(|x| {
                                let ty = lower.ty(x);
                                let written = x.unparenthesized_type();
                                payload_bytes |= !(logical_type_node(lower.reader, file, written)
                                    || logical_param(lower.interner.kind(ty), &generics));
                                ty
                            })
                            .collect(),
                        None => Vec::new(),
                    };
                    variants.push(VariantSig {
                        name: name.text(text).to_string(),
                        payload,
                        span: name.span(),
                        unlisted: v.child(K::Attr).is_some()
                            && proverb_resolve::package::unlisted_variant(v, text),
                    });
                }
            }
            _ => {}
        }
    }
    let mut indices = Vec::new();
    if proverb_resolve::package::is_perm_record(decl)
        && let Some(params) = decl.child(K::Params)
    {
        for p in params.children().filter(|p| p.kind() == K::Param) {
            if let (Some(name), Some(written)) = (
                p.child(K::Ident),
                p.children().find(|c| is_type_node(c.kind())),
            ) {
                indices.push(LogicalIndex {
                    decl: name.index(),
                    name: name.text(text).to_owned(),
                    ty: lower.ty(written),
                });
            }
        }
    }
    lower.equalities.clear();
    let bounds = lower.bounds(decl);
    let equalities = std::mem::take(&mut lower.equalities);
    // written in the spec's names, if the struct is a spec's
    // (`mod.spec.fields`)
    if let Some(generics) = &spec_generics {
        lower.file = class_file;
        lower.generics = generics;
    }
    let align = align.map(|n| {
        let foreign = decl.child(K::Extern).is_some();
        let bytes = !logical && !phantom && fields.iter().any(|f| !f.logical);
        lower.declared_align(id, foreign, bytes, n)
    });
    let foreign_object = crate::objects::imported(decl)
        && (fields.is_empty()
            || fields
                .iter()
                .any(|f| crate::objects::describes(&*lower.interner, f)));
    sigs.insert_adt(
        id,
        AdtSig {
            foreign: decl.child(K::Extern).is_some(),
            foreign_object,
            tied: foreign_object && decl.child(K::TrustedNote).is_none(),
            item: id,
            kind,
            tuple: decl.child(K::TupleFieldList).is_some(),
            name: item.name.clone(),
            file,
            generics,
            bounds,
            equalities,
            indices,
            fields,
            variants,
            align,
            fixed_repr,
            tag,
            tag_values,
            c_payload,
            copy,
            not_discard,
            logical,
            phantom,
            ambient,
            derives_drop,
            merged: reader.is_lang(id, "perm.merged"),
            literal,
            class_span: class_span.unwrap_or(item.name_span),
            logical_tys,
        },
    );
}

/// The names of the functions that a trait declares.
fn interface_names(reader: &Reader<'_>, sigs: &mut Sigs, id: ItemId) {
    let world = &reader.unrecorded().world;
    let item = world.item(id);
    if item.kind != ItemKind::Interface {
        return;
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

/// A trait and its members.
fn interface(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    id: ItemId,
) {
    let world = &reader.unrecorded().world;
    let item = world.item(id);
    if item.kind != ItemKind::Interface {
        return;
    }
    let decl = reader.node(item.file, item.node);
    let generics = read_generics(reader, item.file, decl, &[]);
    let local = local_self(reader, item.file, decl);
    let mut outer = vec![Generic {
        decl: u32::MAX,
        name: "Self".into(),
        kind: GenericKind::Type,
        opaque_index: None,
        maybe_linear: true,
        maybe_local: local,
        copy: false,
        logical: trait_logical(reader, id, &mut Vec::new()),
        literal: false,
        bound_nodes: vec![],
        default: None,
        in_contract: false,
        closed: false,
        counts: false,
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
            reader,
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
            None,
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
        reader,
        target: sigs.target,
        interner: &mut sigs.interner,
        file: item.file,
        generics: &outer,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    let associated_equalities = std::mem::take(&mut lower.equalities);
    // what the trait's bounds fix holds in its members too
    for &m in &methods {
        sigs.fns[m.0 as usize]
            .equalities
            .extend(equalities.iter().copied());
    }
    let declaration = TraitSig {
        file: item.file,
        node: item.node,
        local,
        generics,
        bounds,
        equalities,
        methods,
        associated,
        associated_equalities,
    };
    // Reject an unrepresented prerequisite even on an unused trait.
    // Otherwise a class such as Copy disappears from the interface
    // and an implementation never has to supply that evidence.
    if !inherited.is_empty()
        && let Some(span) = crate::queries::unsupported_supertrait(
            reader.unrecorded(),
            &declaration,
            outer[0].logical,
        )
    {
        sigs.diags.push((
            item.file,
            Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                "this supertrait prerequisite is not supported",
                span,
                "this requirement cannot be checked on implementations",
            ),
        ));
    }
    sigs.traits.insert(id, declaration);
}

/// A constant or a static.
fn value(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    id: ItemId,
) {
    let world = &reader.unrecorded().world;
    let item = world.item(id);
    if !matches!(item.kind, ItemKind::Const | ItemKind::Static) {
        return;
    }
    let decl = reader.node(item.file, item.node);
    let Some(tnode) = decl.children().find(|c| is_type_node(c.kind())) else {
        return;
    };
    let mut lower = Lower {
        heads: &sigs.short_heads,
        reader,
        target: sigs.target,
        interner: &mut sigs.interner,
        file: item.file,
        generics: &[],
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    };
    // `Self` in a constant that a function of an implementation declares
    // (`const.local`); a mistake in that type is reported where it stands
    let owner = item
        .local
        .then(|| crate::associated::around(decl))
        .flatten();
    if let Some(of) = owner.and_then(crate::associated::implemented) {
        let reported = lower.diags.len();
        lower.self_ty = Some(lower.ty(of));
        lower.diags.truncate(reported);
    }
    let ty = lower.ty(tnode);
    let self_ty = lower.self_ty;
    // the name of a `static mut` is its handle (`static.mut.handle`)
    let ty = match world.lang_item(STATIC_MUT) {
        Some(handle) if item.kind == ItemKind::Static && decl.child(K::Mut).is_some() => {
            let stored = sigs.interner.mk_list(&[ty]);
            sigs.interner.mk(Kind::Adt(handle, stored))
        }
        _ => ty,
    };
    sigs.values.insert(id, ty);
    // a constant of a logical type is a logical constant
    // (`const.logical`): a logic fn with no parameters, whose body is
    // the initializer, so that logical code calls it and a proof
    // unfolds it as any logic fn. One whose value has parts is a
    // function too: where the parts are not visible, using the constant
    // calls it (`const.use`)
    let logical = logical_type_node(reader, item.file, tnode);
    if item.kind == ItemKind::Const && (logical || in_parts(sigs.interner.kind(ty))) {
        let constant = constant_fn(reader, item.file, decl, ty, logical, None);
        sigs.fns.push(FnSig {
            self_ty,
            ..constant
        });
    }
}

/// A declared proposition, or an opaque permission, which is a `perm` with
/// no fields.
fn proposition(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    id: ItemId,
) {
    let world = &reader.unrecorded().world;
    let item = world.item(id);
    let decl = reader.node(item.file, item.node);
    let opaque_perm =
        item.kind == ItemKind::Perm && !decl.children().any(|c| c.kind() == K::LBrace);
    if item.kind != ItemKind::Prop && !opaque_perm {
        return;
    }
    let text = reader.text(item.file);
    let generics = read_generics(reader, item.file, decl, &[]);
    let mut lower = Lower {
        some: SomeAt::No,
        heads: &sigs.short_heads,
        reader,
        target: sigs.target,
        interner: &mut sigs.interner,
        file: item.file,
        generics: &generics,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    };
    let mut parameters = |of| -> Vec<LogicalIndex> {
        written_parameters(of)
            .map(|(name, written)| LogicalIndex {
                name: name.text(text).to_owned(),
                decl: name.index(),
                ty: lower.ty(written),
            })
            .collect()
    };
    let params = parameters(decl);
    let arms = decl.child(K::LBrace).map(|_| {
        written_arms(decl)
            .filter_map(|arm| {
                let name = arm.child(K::Ident)?;
                Some(ArmSig {
                    name: name.text(text).to_owned(),
                    span: name.span(),
                    witnesses: parameters(arm),
                    parts: condition_parts(arm, text).len(),
                })
            })
            .collect()
    });
    let bounds = lower.bounds(decl);
    let equalities = lower.equalities;
    let result = sigs.interner.mk(Kind::Prop);
    sigs.props.insert(
        id,
        PropSig {
            generics,
            bounds,
            equalities,
            params,
            result,
            arms,
        },
    );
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
    out: Sigs,
    parts: impl IntoIterator<Item = Sigs>,
    aliases: crate::record::ItemTable<(FileId, u32)>,
    file_of: impl Fn(ItemId) -> FileId,
) -> Sigs {
    // what `out` starts with is indexed already
    let indexed = out.impls.len();
    let mut out = joined(out, parts, file_of);
    index_impls_from(&mut out, indexed);
    out.aliases = aliases;
    out
}

/// The rows of `parts` after those of `out`, with nothing that finds an
/// implementation.
pub(crate) fn joined(
    mut out: Sigs,
    parts: impl IntoIterator<Item = Sigs>,
    file_of: impl Fn(ItemId) -> FileId,
) -> Sigs {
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
        let mut props: Vec<(ItemId, PropSig)> = part.props.into_iter().collect();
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
                adt.map_types(&mut mv);
                a += 1;
            }
            while let Some(f) = fns.get_mut(n).filter(|f| f.file == file) {
                f.map_types(&mut mv);
                f.owner = f.owner.map(|o| ImplId(o.0 + impl_base));
                n += 1;
            }
            while let Some(imp) = impls.get_mut(i).filter(|imp| imp.file == file) {
                imp.map_types(&mut mv);
                for f in imp.consts.iter_mut().filter_map(|c| c.function.as_mut()) {
                    f.0 += fn_base;
                }
                for m in &mut imp.methods {
                    m.0 += fn_base;
                }
                i += 1;
            }
            while let Some((_, tr)) = traits.get_mut(t).filter(|(_, tr)| tr.file == file) {
                tr.map_types(&mut mv);
                for m in &mut tr.methods {
                    m.0 += fn_base;
                }
                t += 1;
            }
            while let Some((_, ty)) = values.get_mut(v).filter(|(id, _)| file_of(*id) == file) {
                *ty = mv(*ty);
                v += 1;
            }
            while let Some((_, prop)) = props.get_mut(q).filter(|(id, _)| file_of(*id) == file) {
                prop.map_types(&mut mv);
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
            out.insert_adt(id, adt);
        }
        out.fns.extend(fns);
        out.impls.extend(impls);
        for (id, tr) in traits {
            out.traits.insert(id, tr);
        }
        for (id, ty) in values {
            out.values.insert(id, ty);
        }
        for (id, prop) in props {
            out.props.insert(id, prop);
        }
        let mut local_fns: Vec<_> = part.local_fns.into_iter().collect();
        local_fns.sort_by_key(|((file, node), _)| (file.0, *node));
        for (local, f) in local_fns {
            out.local_fns.insert(local, FnId(f.0 + fn_base));
        }
        let mut interface_fns: Vec<_> = part.interface_fns.into_iter().collect();
        interface_fns.sort_by_key(|(id, _)| (file_of(*id).0, id.0));
        for (id, names) in interface_fns {
            out.interface_fns.insert(id, names);
        }
        out.diags.extend(part.diags);
    }
    out
}

/// Move the types of bounds and of what they fix, such as into another
/// interner.
fn map_bounds(
    bounds: &mut [TraitApplication],
    equalities: &mut [Equality],
    mv: &mut impl FnMut(Ty) -> Ty,
) {
    for b in bounds {
        b.receiver = mv(b.receiver);
        b.arguments.iter_mut().for_each(|t| *t = mv(*t));
    }
    for e in equalities {
        e.projection = mv(e.projection);
        e.value = mv(e.value);
    }
}

impl AdtSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        map_bounds(&mut self.bounds, &mut [], mv);
        let logical = self.logical_tys.iter_mut().flatten();
        for t in self.align.iter_mut().chain(logical) {
            *t = mv(*t);
        }
        map_bounds(&mut [], &mut self.equalities, mv);
        for index in &mut self.indices {
            index.ty = mv(index.ty);
        }
        for f in &mut self.fields {
            f.ty = mv(f.ty);
        }
        for t in self.variants.iter_mut().flat_map(|v| &mut v.payload) {
            *t = mv(*t);
        }
    }
}

impl AssociatedSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        self.value = self.value.map(&mut *mv);
        self.indexed_value = self.indexed_value.map(&mut *mv);
        for index in &mut self.indices {
            index.ty = mv(index.ty);
        }
        map_bounds(&mut self.bounds, &mut [], mv);
    }
}

impl TraitSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        map_bounds(&mut [], &mut self.associated_equalities, mv);
        map_bounds(&mut self.bounds, &mut self.equalities, mv);
        self.associated.iter_mut().for_each(|a| a.map_types(mv));
    }
}

impl ImplSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        self.self_ty = mv(self.self_ty);
        for c in &mut self.consts {
            c.ty = mv(c.ty);
        }
        for t in self.interface_args.iter_mut().flatten() {
            *t = mv(*t);
        }
        for (_, ty) in &mut self.const_trait_arguments {
            *ty = mv(*ty);
        }
        let logical = self.logical_tys.iter_mut().flatten();
        for t in self.interface_indices.iter_mut().chain(logical) {
            *t = mv(*t);
        }
        map_bounds(&mut self.bounds, &mut self.equalities, mv);
        self.associated.iter_mut().for_each(|a| a.map_types(mv));
        self.inherited.iter_mut().for_each(|(_, t)| *t = mv(*t));
    }
}

impl PropSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        let arms = self.arms.iter_mut().flatten();
        let witnesses = arms.flat_map(|a| &mut a.witnesses);
        for index in self.params.iter_mut().chain(witnesses) {
            index.ty = mv(index.ty);
        }
        self.result = mv(self.result);
        map_bounds(&mut self.bounds, &mut self.equalities, mv);
    }
}

impl FnSig {
    pub(crate) fn map_types(&mut self, mv: &mut impl FnMut(Ty) -> Ty) {
        for p in &mut self.params {
            p.ty = mv(p.ty);
        }
        for entry in &mut self.contract_tys {
            entry.ty = mv(entry.ty);
        }
        self.ret = mv(self.ret);
        for s in &mut self.somes {
            *s = mv(*s);
        }
        for o in &mut self.opaques {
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
        for filled in &mut self.filled {
            filled.full = mv(filled.full);
            for (_, _, t) in &mut filled.args {
                *t = mv(*t);
            }
        }
        self.self_ty = self.self_ty.map(&mut *mv);
        self.written_receiver = self.written_receiver.map(&mut *mv);
        for t in self.logical_tys.iter_mut().flatten() {
            *t = mv(*t);
        }
        map_bounds(&mut self.bounds, &mut [], mv);
        for t in &mut self.projected_copy {
            *t = mv(*t);
        }
        map_bounds(&mut [], &mut self.equalities, mv);
    }
}

/// What the `impl`s are found by: each trait's and each type's, and the
/// methods of each type by name. Built once the `impl`s are all known, and
/// again when module specs fold some together (RFC 0051).
pub(crate) fn index_impls(out: &mut Sigs) {
    out.impls_of_trait = Default::default();
    out.impls_of = Default::default();
    out.adt_methods = Default::default();
    out.primitive_methods = Default::default();
    out.blanket_by_name.clear();
    out.derived_methods = Default::default();
    index_impls_from(out, 0);
}

/// `index_impls` for the `impl`s from `from` on, after those before it,
/// which are indexed already: each list keeps `impl` order.
fn index_impls_from(out: &mut Sigs, from: usize) {
    for i in from..out.impls.unrecorded().len() {
        out.index_impl(i);
    }
}

/// The methods that an implementation gives the values of its type, by its
/// trait's declarations where it has a trait.
struct GivenMethods {
    of: ImplId,
    head: Kind,
    methods: Vec<(String, SelectedMethod)>,
}

impl Sigs {
    // The hash only partitions dependencies. Collisions include both
    // headers in the revision and can only cause extra invalidations.
    fn method_bucket(name: &str) -> u32 {
        name.bytes()
            .fold(2166136261, |n, b| (n ^ u32::from(b)).wrapping_mul(16777619))
    }

    pub(crate) fn blanket_methods(&self, name: &str) -> Option<&Vec<SelectedMethod>> {
        crate::record::record(crate::record::Dep::Blanket(Self::method_bucket(name)));
        self.primitive_methods
            .get(&Kind::Param(0))
            .and_then(|m| m.get(name))
    }

    pub(crate) fn blanket_sets(&self, i: usize) -> Vec<crate::record::Dep> {
        let imp = &self.impls.unrecorded()[i];
        if !matches!(self.interner.global_kind(imp.self_ty), Kind::Param(_)) {
            return vec![];
        }
        self.given_methods(i)
            .into_iter()
            .flat_map(|g| g.methods)
            .map(|(name, _)| crate::record::Dep::Blanket(Self::method_bucket(&name)))
            .collect()
    }

    fn given_methods(&self, i: usize) -> Option<GivenMethods> {
        let imp = &self.impls.unrecorded()[i];
        let head = match self.interner.global_kind(imp.self_ty) {
            // an impl of `Ptr<T>` or `Snap<T>`, found whatever the argument
            Kind::Std(s, _) => Kind::Std(s, List::ANY),
            head => head,
        };
        let known =
            matches!(
                head,
                Kind::Int(_)
                    | Kind::Nat
                    | Kind::LogicInt
                    | Kind::Bool
                    | Kind::Char
                    | Kind::Float(_)
                    | Kind::Str
                    | Kind::Never
                    | Kind::Tuple(_)
                    | Kind::Array(..)
                    | Kind::Slice(_)
                    | Kind::Std(..)
                    | Kind::Adt(..)
            ) || (matches!(head, Kind::Param(_)) && imp.interface.is_some() && !imp.derived);
        if !known {
            return None;
        }
        let of = ImplId(i as u32);
        let declaration = imp.interface.as_ref().and_then(|(def, _)| match def {
            Def::Item(id) if imp.interface_args.is_some() => self.traits.get(id),
            _ => None,
        });
        let (methods, owner) =
            declaration.map_or((&imp.methods, None), |tr| (&tr.methods, Some(of)));
        let named = |&f: &FnId| (self.fns.name(f.0 as usize).to_owned(), (f, owner));
        Some(GivenMethods {
            of,
            head,
            methods: methods.iter().map(named).collect(),
        })
    }

    /// Have an implementation be found by its trait, its type and its
    /// methods.
    pub(crate) fn index_impl(&mut self, i: usize) {
        let id = ImplId(i as u32);
        let imp = &self.impls.unrecorded()[i];
        let receiver = self.interner.global_kind(imp.self_ty);
        if let Some((Def::Item(trait_id), _)) = imp.interface.as_ref() {
            let all = self.impls_of_trait.entry(*trait_id).or_default();
            all.insert(receiver, id);
        }
        if let Kind::Adt(adt, _) = receiver {
            insert_impl(self.impls_of.entry(adt).or_default(), id);
        }
        for &f in imp.methods.iter().filter(|_| imp.universal) {
            let name = self.fns.name(f.0 as usize).to_owned();
            self.universal_methods.entry(name).or_default().push(f);
        }
        let Some(GivenMethods { of, head, methods }) = self.given_methods(i) else {
            return;
        };
        for (name, method) in methods {
            if let Kind::Adt(adt, _) = head {
                let named = self.adt_methods.entry(adt).or_default();
                let named = named.entry(name).or_default();
                let at = named.partition_point(|(other, _)| other.0 <= of.0);
                named.insert(at, (of, method));
            } else {
                let named = self.primitive_methods.entry(head.method_key()).or_default();
                if matches!(head, Kind::Param(_)) {
                    insert_impl(
                        self.blanket_by_name
                            .entry(Self::method_bucket(&name))
                            .or_default(),
                        id,
                    );
                }
                let named = std::sync::Arc::make_mut(named).entry(name).or_default();
                let before = |(_, owner): &SelectedMethod| owner.is_none_or(|o| o.0 <= of.0);
                let at = match method.1 {
                    Some(_) => named.partition_point(before),
                    None => named.len(),
                };
                named.insert(at, method);
            }
        }
    }

    /// Undo [`Sigs::index_impl`], while the row and its trait are as they
    /// were then. Not for a derived trait's implementation.
    pub(crate) fn unindex_impl(&mut self, i: usize) {
        let id = ImplId(i as u32);
        let imp = &self.impls.unrecorded()[i];
        let receiver = self.interner.global_kind(imp.self_ty);
        if let Some((Def::Item(trait_id), _)) = imp.interface.as_ref() {
            let all = self.impls_of_trait.entry(*trait_id).or_default();
            all.remove(receiver, id);
        }
        if let Kind::Adt(adt, _) = receiver {
            let all = self.impls_of.entry(adt).or_default();
            all.retain(|other| *other != id);
        }
        let Some(GivenMethods { of, head, methods }) = self.given_methods(i) else {
            return;
        };
        for (name, method) in methods {
            if let Kind::Adt(adt, _) = head {
                let named = self.adt_methods.entry(adt).or_default();
                if let Some(all) = named.get_mut(&name) {
                    all.retain(|(other, _)| *other != of);
                    if all.is_empty() {
                        named.remove(&name);
                    }
                }
            } else {
                let named = self.primitive_methods.entry(head.method_key()).or_default();
                if matches!(head, Kind::Param(_))
                    && let Some(all) = self.blanket_by_name.get_mut(&Self::method_bucket(&name))
                {
                    all.retain(|other| *other != id);
                }
                let named = std::sync::Arc::make_mut(named);
                if let Some(all) = named.get_mut(&name) {
                    all.retain(|other| *other != method);
                    if all.is_empty() {
                        named.remove(&name);
                    }
                }
            }
        }
    }
}

/// Add the signatures of one declaration at the root of a file to `sigs`.
/// `item` is what it declares, if that has a name of its own.
pub(crate) fn collect_declaration(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    item: Option<ItemId>,
    file: FileId,
    decl: Node<'_>,
) {
    match (decl.kind(), item) {
        (K::MacroItem, _)
            if declaring::entry(reader, file, decl) && !declaring::producer(reader, file, decl) =>
        {
            sigs.declaring_templates = true;
        }
        (K::MacroItem, _) if collect_non_expression_macro(reader, sigs, file, decl) => {}
        (K::FnItem | K::MacroItem, _) => {
            function(
                reader,
                sigs,
                aliases,
                file,
                decl,
                &[],
                None,
                None,
                None,
                None,
            );
        }
        (K::ImplItem, _) => implementation(reader, sigs, aliases, file, decl),
        (_, Some(id)) => {
            data(reader, sigs, aliases, id);
            interface_names(reader, sigs, id);
            interface(reader, sigs, aliases, id);
            value(reader, sigs, aliases, id);
            proposition(reader, sigs, aliases, id);
        }
        _ => {}
    }
    class_arguments(sigs, reader, file, decl);
}

/// When a method exposes a private name, its impl header is still
/// enough to reject a handwritten class. Do not check any bodies in a
/// program that failed resolution, or report errors in unrelated items.
pub fn exposed_class_impls(resolved: &Resolved) -> Vec<(FileId, Diagnostic)> {
    let reader = Reader::new(resolved);
    let mut errors = Vec::new();
    for (i, names) in resolved.files.iter().enumerate() {
        let exposed = || {
            names
                .diags
                .iter()
                .filter(|d| d.code == proverb_resolve::codes::SIGNATURE_EXPOSES)
        };
        if exposed().next().is_none() {
            continue;
        }
        let file = FileId(i as u32);
        for n in resolved.world.file(file).parsed.tree.root().children() {
            if n.kind() == K::ImplItem
                && n.child(K::For).is_some()
                && exposed().any(|d| (n.span().start..n.span().end).contains(&d.primary.span.start))
                && let Some(site) = n.children().find(|c| is_type_node(c.kind()))
                && let Some(last) = last_segment(site)
                && let Some(def) = reader.def(file, last.index())
                && let Some(error) = class_impl_error(&reader, file, site, def)
            {
                errors.push((file, error));
            }
        }
    }
    errors
}

fn class_impl_error(
    reader: &Reader<'_>,
    file: FileId,
    site: Node<'_>,
    def: Def,
) -> Option<Diagnostic> {
    // The byte classes have ordinary trait heads for resolution and
    // dispatch. Their implementations come only from the library or a
    // compiler-generated derive, even inside the declaring type's module.
    if let Def::Item(id) = def
        && let Some(class) = crate::bytes::Class::of(reader, id)
        && !reader.unrecorded().world.in_std(reader.module(file))
        && !reader
            .unrecorded()
            .world
            .file(file)
            .expansion
            .as_ref()
            .is_some_and(|e| e.origin(site.span().start).is_some())
    {
        let name = class.name();
        return Some(
            Diagnostic::new(
                codes::CLASS_IMPLEMENTED,
                format!("`{name}` is derived, not implemented"),
                site.span(),
                "a byte class",
            )
            .help(format!(
                "write `#[derive({name})]` on the type's declaration"
            )),
        );
    }
    // A class is derived by the compiler, never implemented
    // (`types.class.derive.compiler`).
    if let Some((class, _, _)) = std_name(Some(def)).filter(|(name, _, _)| {
        matches!(
            *name,
            "Copy" | "Discard" | "Send" | "Logical" | "Ambient" | "Literal"
        )
    }) {
        let help = if class == "Discard" {
            "every type is `Discard` unless it is declared `#[derive(!Discard)]`".to_string()
        } else if class == "Send" {
            "a type has `Send` unless one of its parts has to stay on one thread".to_string()
        } else {
            format!("write `#[derive({class})]` on the type's declaration")
        };
        return Some(
            Diagnostic::new(
                codes::CLASS_IMPLEMENTED,
                format!("`{class}` is derived, not implemented"),
                site.span(),
                "a class",
            )
            .help(help)
            .note("the compiler derives `Copy`, `Logical` and `!Discard`, and checks what each requires of the fields"),
        );
    }
    None
}

fn implementation(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
) {
    let generics = read_generics(reader, file, n, &[]);
    implementation_with(reader, sigs, aliases, file, n, generics, None);
}

fn implementation_with(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    generics: Vec<Generic>,
    concrete: Option<Ty>,
) {
    let text = reader.text(file);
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
        target: sigs.target,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
    };
    let self_ty = concrete.unwrap_or_else(|| match ty_node {
        Some(t) => lower.ty(t),
        None => lower.interner.mk(Kind::Unknown),
    });
    if implements && matches!(lower.interner.kind(self_ty), Kind::Any(..)) {
        lower.diags.push((
            file,
            Diagnostic::new(
                crate::codes::GENERIC_REQUIREMENT,
                "a trait value cannot implement a trait",
                n.span(),
                "this implementation names an Any type",
            )
            .help("implement the trait on a struct containing the value"),
        ));
    }
    let interface = iface.and_then(|i| {
        let last = last_segment(i)?;
        Some((reader.def(file, last.index())?, last.text(text).to_string()))
    });
    // Do not let an illegal blanket displace structural evidence while
    // the other declarations (including std itself) are being checked.
    if let Some((Def::Item(id), name)) = &interface
        && matches!(lower.interner.kind(self_ty), Kind::Param(_))
        && ["typed", "model", "scope", "scope_mut", "drop", "fungible"]
            .iter()
            .any(|k| reader.is_lang(*id, k))
    {
        lower.diags.push((file,Diagnostic::new(codes::BLANKET_IMPL,
            format!("a blanket implementation of `{name}` would replace compiler-supplied implementations"),
            crate::founded::header(reader,file,n.index()),"this implementation covers a type parameter")
            .help("implement the trait for a specific declared type")));
        return;
    }
    let mut interface_indices = Vec::new();
    let mut const_trait_arguments = Box::default();
    let interface_args: Option<Vec<Ty>> = match (iface, interface.as_ref()) {
        (Some(path), Some((Def::Item(id), _))) => {
            let parameters = sigs.coherence_parameters.entry(*id).or_insert_with(|| {
                generics_of(reader, *id)
                    .into_iter()
                    .map(|p| p.kind)
                    .collect()
            });
            let declared = generics_of(reader, *id);
            let mut args = lower.generic_arguments(last_args(path), &declared);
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
            if parameters.contains(&GenericKind::Const) {
                const_trait_arguments = parameters
                    .iter()
                    .copied()
                    .zip(args.iter().copied())
                    .collect();
            }
            lower.trait_defaults(*id, &declared, &mut args, self_ty);
            if args.len() != parameters.len() {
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
    let logical_tys = logical_tys(&mut lower, file, &generics);
    // its associated constants (`items.impl.const`)
    let consts: Vec<ConstSig> = n
        .child(K::ItemList)
        .into_iter()
        .flat_map(|list| list.children())
        .filter(|c| c.kind() == K::ConstItem)
        .filter_map(|c| {
            let name = c.child(K::Ident)?.text(text).to_string();
            let tnode = c.children().find(|t| is_type_node(t.kind()))?;
            Some(ConstSig {
                name,
                node: c.index(),
                ty: lower.ty(tnode),
                function: None,
            })
        })
        .collect();
    if let (Some(site), Some((def, _))) = (iface, &interface)
        && let Some(error) = class_impl_error(reader, file, site, *def)
    {
        sigs.diags.push((file, error));
    }
    let universal = matches!(sigs.interner.kind(self_ty), Kind::Param(_))
        && matches!(&interface, Some((Def::Item(id), _))
            if reader.module(reader.item(*id).file) == reader.module(file))
        && matches!(generics.as_slice(), [g] if g.kind == GenericKind::Type && !g.copy
            && !g.logical && !g.literal && !g.closed && g.bound_nodes.iter().all(|&at| reader.node(file, at).child(K::Question).is_some()))
        && bounds.is_empty()
        && equalities.is_empty();
    let id = ImplId(sigs.impls.unrecorded().len() as u32);
    sigs.impls.push(ImplSig {
        file,
        node: n.index(),
        self_ty,
        interface,
        interface_args,
        const_trait_arguments,
        interface_indices,
        generics: generics.clone(),
        logical_tys,
        bounds,
        equalities,
        methods: Vec::new(),
        associated,
        inherited: Vec::new(),
        consts,
        universal,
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
            None,
        );
        if let Some((Def::Item(iface), _)) = &sigs.impls[id.0 as usize].interface {
            let decl = reader.item(*iface);
            sigs.fns[fid.0 as usize].vis = decl.vis;
            sigs.fns[fid.0 as usize].visibility_file = decl.file;
        }
        sigs.impls[id.0 as usize].methods.push(fid);
    }
    for k in 0..sigs.impls[id.0 as usize].consts.len() {
        let imp = &sigs.impls[id.0 as usize];
        let constant = &imp.consts[k];
        let decl = reader.node(file, constant.node);
        let logical = decl
            .children()
            .find(|c| is_type_node(c.kind()))
            .is_some_and(|t| logical_type_node(reader, file, t));
        if logical || !imp.generics.is_empty() || in_parts(sigs.interner.kind(constant.ty)) {
            let f = constant_fn(reader, file, decl, constant.ty, logical, Some((id, imp)));
            let fid = sigs.fns.push(f);
            sigs.impls[id.0 as usize].consts[k].function = Some(fid);
        }
    }
}

/// Whether a constant of this type has a value with parts.
fn in_parts(kind: Kind) -> bool {
    matches!(kind, Kind::Adt(..) | Kind::Tuple(_) | Kind::Array(..))
}

/// A constant as a function with no parameters, whose body is the
/// constant's initializer. `owner` is the implementation that declares it.
fn constant_fn(
    reader: &Reader<'_>,
    file: FileId,
    decl: Node<'_>,
    ret: Ty,
    logic: bool,
    owner: Option<(ImplId, &ImplSig)>,
) -> FnSig {
    let name = decl.child(K::Ident);
    let imp = owner.map(|(_, imp)| imp);
    FnSig {
        opaques: Vec::new(),
        some_params: 0,
        somes: Vec::new(),
        projected_copy: Vec::new(),
        inherited_generics: imp.map_or(0, |i| i.generics.len()),
        needs: Vec::new(),
        name: name.map_or_else(String::new, |n| n.text(reader.text(file)).to_string()),
        file,
        node: decl.index(),
        name_span: name.map_or(decl.span(), |n| n.span()),
        vis: reader.unrecorded().world.visibility_of(file, decl),
        visibility_file: file,
        generics: imp.map_or_else(Vec::new, |i| i.generics.clone()),
        logical_tys: imp.map_or_else(Vec::new, |i| i.logical_tys.clone()),
        receiver: None,
        written_receiver: None,
        params: Vec::new(),
        contract_tys: Vec::new(),
        ret,
        ret_mode: Mode::Val,
        ret_places: Vec::new(),
        ret_span: decl
            .children()
            .find(|c| is_type_node(c.kind()))
            .map(|t| t.span()),
        logic,
        erase: false,
        open: false,
        owner: owner.map(|(id, _)| id),
        self_ty: imp.map(|i| i.self_ty),
        trait_owner: None,
        bounds: imp.map_or_else(Vec::new, |i| i.bounds.clone()),
        equalities: imp.map_or_else(Vec::new, |i| i.equalities.clone()),
        filled: Vec::new(),
        restated_by: None,
        restates: None,
        decidable: None,
    }
}

impl Sigs {
    /// Whether a function of the type `of` has this name, of any
    /// implementation.
    pub(crate) fn has_function(&self, of: crate::associated::Root, name: &str) -> bool {
        let own = match of {
            crate::associated::Root::Data(id) => self
                .adt_methods
                .get(&id)
                .is_some_and(|all| all.contains_key(name)),
            crate::associated::Root::Primitive(i) => {
                let kind = crate::associated::primitive_kind(i).method_key();
                self.primitive_methods
                    .get(&kind)
                    .is_some_and(|all| all.contains_key(name))
            }
        };
        own || self.derived_method(name).is_some()
    }
}

/// The implementation that declares an associated constant, and which of
/// its constants it is.
pub(crate) fn declared_const(
    sigs: &Sigs,
    constant: &crate::associated::Constant<'_>,
) -> Option<(ImplId, usize)> {
    let impls = sigs.impls.unrecorded();
    let at = (constant.file, constant.owner.index());
    let is = |id: &ImplId| {
        let imp = &impls[id.0 as usize];
        (imp.file, imp.node) == at
    };
    // which one it is was read with its declaration
    let id = match constant.of {
        crate::associated::Root::Data(of) => *sigs
            .impls_of
            .unrecorded()
            .get(&of)?
            .iter()
            .find(|id| is(id))?,
        crate::associated::Root::Primitive(_) => (0..impls.len() as u32).map(ImplId).find(is)?,
    };
    let decl = constant.decl.index();
    let k = (sigs.impls[id.0 as usize].consts.iter()).position(|c| c.node == decl)?;
    Some((id, k))
}

/// Each generic's type where it is a logical parameter that is not an
/// opaque index, `<prior: Asset<C>>`: its written bound, read as a type.
fn logical_tys<S: Store>(
    lower: &mut Lower<'_, '_, S>,
    file: FileId,
    generics: &[Generic],
) -> Vec<Option<Ty>> {
    generics
        .iter()
        .map(|g| {
            if g.kind != GenericKind::Logical || g.opaque_index.is_some() {
                return None;
            }
            let bound = lower.reader.node(file, *g.bound_nodes.first()?);
            Some(lower.ty(bound.bound_type()?))
        })
        .collect()
}

/// The predicates of `decl`'s `where` clause.
fn where_predicates(decl: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    decl.child(K::WhereClause)
        .into_iter()
        .flat_map(|w| w.children())
        .filter(|w| w.kind() == K::WherePred)
}

#[allow(clippy::too_many_arguments)]
fn function(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    outer: &[Generic],
    self_ty: Option<Ty>,
    owner: Option<ImplId>,
    trait_context: Option<TraitApplication>,
    projected: Option<(String, Ty)>,
) -> FnId {
    let signature = function_signature(
        reader,
        sigs,
        aliases,
        file,
        n,
        outer,
        self_ty,
        owner,
        trait_context,
        projected,
    );
    sigs.fns.push(signature)
}

// A quoted module function also needs an ordinary signature. It does
// not acquire a runtime identity until its template is instantiated.
#[allow(clippy::too_many_arguments)]
fn function_signature(
    reader: &Reader<'_>,
    sigs: &mut Sigs,
    aliases: &crate::record::ItemTable<(FileId, u32)>,
    file: FileId,
    n: Node<'_>,
    outer: &[Generic],
    self_ty: Option<Ty>,
    owner: Option<ImplId>,
    trait_context: Option<TraitApplication>,
    projected: Option<(String, Ty)>,
) -> FnSig {
    let text = reader.text(file);
    let producer = declaring::producer(reader, file, n);
    let implementation = owner.map(|i| reader.node(file, sigs.impls[i.0 as usize].node));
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
    let name = n.child(K::Ident);
    let logic = n.child(K::Logic).is_some();
    let mut filled = Vec::new();
    // An opaque result needs its declaration number before the
    // signature is complete. This is allocation, not a table read.
    let fid = sigs.fns.next_id();
    let mut lower = Lower {
        heads: &sigs.short_heads,
        reader,
        target: sigs.target,
        interner: &mut sigs.interner,
        file,
        generics: &generics,
        scoped_indices: None,
        value_params: Vec::new(),
        body_locals: false,
        field_params: Vec::new(),
        components: Vec::new(),
        own_indices: Vec::new(),
        keep_own_indices: false,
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
                    let Some(s) = p
                        .child(K::SelfLower)
                        .or_else(|| declaring::parameter_token(p))
                    else {
                        continue;
                    };
                    receiver = Some((mode, s.index()));
                    // Diagnose the receiver once, before a written reference
                    // could also be rejected as a mode inside a type.
                    if logic && (mode != Mode::Val || p.child(K::RefType).is_some()) {
                        lower.diags.push((
                            file,
                            Diagnostic::new(
                                codes::LOGIC_REFERENCE,
                                "this logic fn takes a reference as its receiver",
                                p.span(),
                                "a logical receiver must be a value",
                            )
                            .help(LOGIC_RECEIVER_HELP),
                        ));
                        continue;
                    }
                    written_receiver = p
                        .children()
                        .find(|n| is_type_node(n.kind()))
                        .map(|n| lower.ty(n));
                }
                K::Param => {
                    let (Some(pname), Some(tnode)) = (
                        p.child(K::Ident).or_else(|| declaring::parameter_token(p)),
                        p.children().find(|c| is_type_node(c.kind())),
                    ) else {
                        continue;
                    };
                    let (mode, inner) = mode_of(tnode);
                    lower.some = some_at;
                    let ty = match inner {
                        _ if let Some(dots) = p.child(K::DotDot) => {
                            let mut after = ps
                                .children()
                                .filter(|q| q.kind() == K::Param && q.index() > p.index());
                            let last = after.next().is_none_or(|next| {
                                after.next().is_none()
                                    && next.child(K::DotDot).is_none()
                                    && next
                                        .children()
                                        .find(|c| is_type_node(c.kind()))
                                        .is_some_and(|ty| lower.option_record(ty))
                            });
                            if n.kind() == K::MacroItem && mode == Mode::Val && last {
                                lower.variadic_index(tnode)
                            } else {
                                lower.error(Diagnostic::new(
                                    codes::MACRO_UNSUPPORTED,
                                    "expected a final positional macro parameter",
                                    dots.span(),
                                    "collect trailing arguments by value",
                                ))
                            }
                        }
                        Some(t) if producer && mode == Mode::Val => {
                            lower.signature_ty(t, n.index())
                        }
                        _ if n.kind() == K::MacroItem => {
                            // The caller supplies a string literal. Only the
                            // private computation receives an opaque Name.
                            if mode == Mode::Val
                                && last_args(tnode).is_none()
                                && matches!(last_segment(tnode).and_then(|n| reader.def(file, n.index())),
                                    Some(Def::Item(id)) if reader.std().is_lang(id, "macros.name"))
                            {
                                lower.mk(Kind::Str)
                            } else if mode == Mode::Val
                                && let Some(ty) = lower.macro_constant(tnode)
                            {
                                ty
                            } else if mode == Mode::Val
                                && lower.option_record(tnode)
                                && !ps
                                    .children()
                                    .any(|q| q.kind() == K::Param && q.index() > p.index())
                            {
                                lower.ty(tnode)
                            } else {
                                lower.expression_index(tnode)
                            }
                        }
                        Some(t)
                            if n.kind() == K::FnItem
                                && owner.is_none()
                                && lower.trait_context.is_none()
                                && mode == Mode::Val =>
                        {
                            lower.signature_ty(t, n.index())
                        }
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    };
                    lower.some = SomeAt::No;
                    // later parameters and the result may take it as a
                    // logical type argument (`types.param.index`)
                    lower.value_params.push(pname.index());
                    params.push(ParamSig {
                        name: pname.text(text).to_string(),
                        decl: pname.index(),
                        mode,
                        ty,
                        span: tnode.span(),
                        proof_type: p.proof_annotation().map(Node::index),
                        mutable: p.child(K::Mut).is_some(),
                    });
                }
                _ => {}
            }
        }
    }
    // Result projections can also inherit from a where predicate.
    // Lower the predicates once all value parameters are in scope.
    let bounds = lower.bounds_within(implementation.map(|i| (i, outer.len())), n);
    if n.child(K::WhereClause).is_some() {
        lower.extra_bounds = &bounds;
    }
    lower.some = match some_at {
        SomeAt::Param => SomeAt::Value,
        other => other,
    };
    let (ret, ret_mode, ret_places, ret_span) = match n.child(K::Ret) {
        None => {
            let unit = lower.interner.mk_list(&[]);
            (
                lower.interner.mk(Kind::Tuple(unit)),
                Mode::Val,
                Vec::new(),
                None,
            )
        }
        Some(r) => match r.child(K::NamedRet) {
            Some(named) => {
                // Retain share carriers and opaque logical result types for
                // ordinary inference. Charter telescopes check their indices
                // and stakes.
                let mut tys = Vec::new();
                let mut modes = Vec::new();
                // the results are one tuple's components
                lower.components.push(Vec::new());
                for p in named.children().filter(|c| c.kind() == K::Param) {
                    let Some(tnode) = p.children().find(|c| is_type_node(c.kind())) else {
                        continue;
                    };
                    let (m, inner) = mode_of(tnode);
                    modes.push(m);
                    tys.push(match inner {
                        Some(t) => lower.ty(t),
                        None => lower.interner.mk(Kind::Unknown),
                    });
                    // later results may take it as a logical type argument
                    // (`types.tuple.dependent`); a part without a name keeps
                    // its position
                    if let Some(frame) = lower.components.last_mut() {
                        frame.push(p.child(K::Ident).map_or(u32::MAX, |name| name.index()));
                    }
                }
                lower.components.pop();
                if tys.len() == 1 {
                    (tys[0], modes[0], Vec::new(), Some(named.span()))
                } else {
                    let l = lower.interner.mk_list(&tys);
                    let ty = lower.interner.mk(Kind::Tuple(l));
                    let (mode, places) = tuple_of_places(&modes);
                    (ty, mode, places, Some(named.span()))
                }
            }
            None => match r.children().find(|c| is_type_node(c.kind())) {
                // `-> (&mut A, &mut B)`: a tuple of places (`fn.accessor.one`)
                Some(tnode)
                    if n.kind() != K::MacroItem
                        && tnode.kind() == K::TupleType
                        && tnode.children().filter(|c| !c.is_token()).count() > 1
                        && tnode
                            .children()
                            .filter(|c| !c.is_token())
                            .all(|c| c.kind() == K::RefType) =>
                {
                    let (modes, tys): (Vec<Mode>, Vec<Ty>) = tnode
                        .children()
                        .filter(|c| !c.is_token())
                        .map(|c| {
                            let (m, inner) = mode_of(c);
                            let t = match inner {
                                Some(t) => lower.ty(t),
                                None => lower.interner.mk(Kind::Unknown),
                            };
                            (m, t)
                        })
                        .unzip();
                    let l = lower.interner.mk_list(&tys);
                    let ty = lower.interner.mk(Kind::Tuple(l));
                    let (mode, places) = tuple_of_places(&modes);
                    (ty, mode, places, Some(tnode.span()))
                }
                Some(tnode) => {
                    let (mode, inner) = mode_of(tnode);
                    let ty = if let Some((_, ty)) = projected.as_ref() {
                        *ty
                    } else {
                        match inner {
                            Some(t) if producer && mode == Mode::Val => {
                                let payload = declaring::output(reader, file, t).unwrap_or(t);
                                // Keep the resolved trait in the type across
                                // helper calls. Only the guest handle erases it.
                                let code = if let Some(pred) =
                                    last_args(payload).and_then(|args| args.child(K::WherePred))
                                    && let Some(subject) = pred.child(K::PathType)
                                    && let Some(item) = lower.reader.std().lang_item("macros.impl")
                                {
                                    let ty = lower.ty(subject);
                                    let args = if let Some(interface) =
                                        declaring::result_trait(reader, file, pred)
                                    {
                                        let empty = lower.interner.mk_list(&[]);
                                        let index = lower.mk(Kind::Trait(interface, empty));
                                        lower.interner.mk_list(&[ty, index])
                                    } else {
                                        lower.interner.mk_list(&[ty])
                                    };
                                    lower.mk(Kind::Adt(item, args))
                                } else {
                                    lower.signature_ty(payload, n.index())
                                };
                                if payload.index() != t.index()
                                    && let Some(result) = reader.std().lang_item("result")
                                    && let Some(error) = reader.std().lang_item("macros.error")
                                {
                                    let empty = lower.interner.mk_list(&[]);
                                    let err = lower.mk(Kind::Adt(error, empty));
                                    let parts = lower.interner.mk_list(&[code, err]);
                                    lower.mk(Kind::Adt(result, parts))
                                } else {
                                    code
                                }
                            }
                            _ if n.kind() == K::MacroItem => lower
                                .fallible_index(tnode, true)
                                .unwrap_or_else(|| lower.code_index(tnode, true)),
                            Some(t)
                                if n.kind() == K::FnItem
                                    && owner.is_none()
                                    && lower.trait_context.is_none()
                                    && mode == Mode::Val =>
                            {
                                lower.signature_ty(t, n.index())
                            }
                            Some(t) => lower.ty(t),
                            None => lower.interner.mk(Kind::Unknown),
                        }
                    };
                    (ty, mode, Vec::new(), Some(tnode.span()))
                }
                None => (
                    lower.interner.mk(Kind::Unknown),
                    Mode::Val,
                    Vec::new(),
                    None,
                ),
            },
        },
    };
    lower.some = SomeAt::No;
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
            maybe_local: flags & HIDDEN_LOCAL != 0,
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
    let mut projected_copy = Vec::new();
    for pred in implementation
        .into_iter()
        .chain([n])
        .flat_map(where_predicates)
    {
        if let Some(receiver) = pred.children().find(|c| is_type_node(c.kind()))
            && pred
                .child(K::Bounds)
                .into_iter()
                .flat_map(|b| b.children())
                .filter(|b| b.kind() == K::Bound)
                .any(|b| {
                    b.child(K::PathType)
                        .and_then(last_segment)
                        .and_then(|seg| std_name(lower.reader.def(file, seg.index())))
                        .is_some_and(|(name, _, _)| name == "Copy")
                })
        {
            let ty = lower.ty(receiver);
            if matches!(lower.interner.kind(ty), Kind::Associated(..)) {
                projected_copy.push(ty);
            }
        }
    }
    let mut bounds = bounds.clone();
    let mut equalities = std::mem::take(&mut lower.equalities);
    // Use a directly fixed input consistently in both a bound and its
    // binding keys. For S: Source<Value = A>, F: Op<S::Value, Output = B>,
    // the body and its dictionary must agree on Op<A> and <F as Op<A>>::Output.
    if !equalities.is_empty() {
        for bound in &mut bounds {
            let fixed: Vec<_> = bound
                .arguments
                .iter()
                .map(|&arg| {
                    equalities
                        .iter()
                        .find(|e| e.projection == arg)
                        .map_or(arg, |e| e.value)
                })
                .collect();
            if fixed == bound.arguments {
                continue;
            }
            for e in &mut equalities {
                if let Kind::Associated(i, m, l, own) = lower.interner.kind(e.projection)
                    && i == bound.interface
                    && let Some((receiver, args)) = lower.interner.global_list(l).split_first()
                    && *receiver == bound.receiver
                    && args == bound.arguments
                {
                    let mut parts = vec![bound.receiver];
                    parts.extend_from_slice(&fixed);
                    let list = lower.interner.mk_list(&parts);
                    e.projection = lower.interner.mk(Kind::Associated(i, m, list, own));
                }
            }
            bound.arguments = fixed;
        }
    }
    // every permission entry's type; what is wrong with one is reported
    // where it is checked, not here
    let contract_tys: Vec<_> = [K::Needs, K::Gives]
        .into_iter()
        .flat_map(|clause| {
            contract_entries(n, clause)
                .enumerate()
                .map(move |(position, entry)| (clause, position, entry))
        })
        .filter_map(|(clause, position, entry)| {
            if entry.proof_annotation().is_some() {
                return None;
            }
            let annotation = entry.children().find(|n| is_type_node(n.kind()))?;
            let (mode, path) = mode_of(annotation);
            let path = path?;
            // an entry of `gives` may take a named result as a logical type
            // argument, as a later result may (`fn.result.logical`)
            lower.components.push(match clause {
                K::Gives => result_names(n),
                _ => Vec::new(),
            });
            let ty = lower.ty(path);
            lower.components.pop();
            Some(RecordEntry {
                position,
                node: entry.index(),
                mode,
                ty,
            })
        })
        .collect();
    let needs = contract_entries(n, K::Needs)
        .map(|entry| NeedSlot {
            label: entry.child(K::Ident).map(|l| l.text(text).to_owned()),
            span: entry.span(),
            proof: entry.proof_annotation().is_some(),
            permission: contract_tys.iter().position(|e| e.node == entry.index()),
        })
        .collect();
    let logical_tys = logical_tys(&mut lower, file, &generics);
    FnSig {
        inherited_generics: outer.len(),
        needs,
        name: projected.map_or_else(
            || name.map_or_else(String::new, |n| n.text(text).to_string()),
            |(name, _)| name,
        ),
        file,
        node: n.index(),
        name_span: name.map_or(n.span(), |n| n.span()),
        // the file's own declaration, which its text covers
        vis: reader.unrecorded().world.visibility_of(file, n),
        visibility_file: file,
        generics,
        logical_tys,
        receiver,
        written_receiver,
        params,
        contract_tys,
        ret,
        opaques,
        some_params,
        somes,
        ret_mode,
        ret_places,
        ret_span,
        logic,
        erase: proverb_resolve::erase_attr(n, text),
        open: n.child(K::OpenMark).is_some(),
        owner,
        self_ty,
        trait_owner: None,
        projected_copy,
        bounds,
        equalities,
        filled,
        restated_by: None,
        restates: None,
        decidable: proverb_syntax::decidable(n).map(|d| match proverb_syntax::decidable_proof(d) {
            None => Decidable::Body,
            Some(p) => {
                Decidable::By(last_segment(p).and_then(
                    |name| match reader.def(file, name.index()) {
                        Some(Def::Item(id)) => Some(id),
                        _ => None,
                    },
                ))
            }
        }),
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
        Kind::Associated(id, m, l, own) => Kind::Associated(id, m, each(store, l, out, somes), own),
        Kind::FnPtr(l, r, ext) => Kind::FnPtr(
            each(store, l, out, somes),
            hide_result(store, r, f, args, out, somes),
            ext,
        ),
        Kind::Lent(t, m) => Kind::Lent(hide_result(store, t, f, args, out, somes), m),
        Kind::Entry(t, m) => Kind::Entry(hide_result(store, t, f, args, out, somes), m),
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
        Kind::Associated(_, _, l, _) => list(l, depth, true, found),
        Kind::Slice(t) | Kind::HiddenValue(t) | Kind::Lent(t, _) | Kind::Entry(t, _) => {
            occurs(store, t, depth, i, inside, found)
        }
        Kind::Array(a, b) | Kind::Arrow(a, b) | Kind::Equal(a, b) => {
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
        Kind::Associated(id, m, l, own) => Kind::Associated(
            id,
            m,
            list(store, l, by, cutoff),
            list(store, own, by, cutoff),
        ),
        Kind::Trait(id, l) => Kind::Trait(id, list(store, l, by, cutoff)),
        Kind::Hidden(l, flags) => Kind::Hidden(list(store, l, by, cutoff), flags),
        Kind::Array(t, n) => Kind::Array(shift(store, t, by, cutoff), shift(store, n, by, cutoff)),
        Kind::Slice(t) => Kind::Slice(shift(store, t, by, cutoff)),
        Kind::HiddenValue(t) => Kind::HiddenValue(shift(store, t, by, cutoff)),
        Kind::Lent(t, m) => Kind::Lent(shift(store, t, by, cutoff), m),
        Kind::Entry(t, m) => Kind::Entry(shift(store, t, by, cutoff), m),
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
        Kind::Associated(id, m, l, own) => Kind::Associated(
            id,
            m,
            list(store, l, witnesses, depth),
            list(store, own, witnesses, depth),
        ),
        Kind::Trait(id, l) => Kind::Trait(id, list(store, l, witnesses, depth)),
        Kind::Hidden(l, flags) => Kind::Hidden(list(store, l, witnesses, depth), flags),
        Kind::Array(t, n) => Kind::Array(
            instantiate(store, t, witnesses, depth),
            instantiate(store, n, witnesses, depth),
        ),
        Kind::Slice(t) => Kind::Slice(instantiate(store, t, witnesses, depth)),
        Kind::HiddenValue(t) => Kind::HiddenValue(instantiate(store, t, witnesses, depth)),
        Kind::Lent(t, m) => Kind::Lent(instantiate(store, t, witnesses, depth), m),
        Kind::Entry(t, m) => Kind::Entry(instantiate(store, t, witnesses, depth), m),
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
