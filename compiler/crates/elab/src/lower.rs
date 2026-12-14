//! One function body to core statements (`elab.table`).
//!
//! An expression becomes the statements that compute it and an operand
//! for its value: a constant, or a copy or move of a place. A value with no
//! place of its own is put in a temporary, `_tN`, declared where it is
//! computed and ended with the block around it. A local of the source keeps
//! its name, with `_N` after it where an earlier local of the function has
//! the name.

use crate::Names;
use crate::codes::not_yet;
use crate::logic::charter::{self, RuntimeResult};
use proverb_core::{
    Arg, Arm, FnDecl, Ix, Operand, Param, Place, RVal, Root, Stmt, Term, Ty as CTy,
};
use proverb_resolve::{Def, FileId, ItemId, LocalKind, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};
use proverb_types::items::{Generic, GenericKind};
use proverb_types::ty::{FastHasher, FastMap};
use proverb_types::{Body, Checked, FnId, FnSig, IntTy, Kind, Mode, Sigs, Ty, View};
use std::collections::{BTreeMap, HashSet};

type HashMap<K, V> = FastMap<K, V>;
type FastSet<K> = HashSet<K, std::hash::BuildHasherDefault<FastHasher>>;

/// Primitive integer operands need a saved read only across possible effects.
fn operand_effects(n: Node<'_>) -> bool {
    matches!(n.kind(), K::CallExpr | K::MethodCall | K::AssignExpr)
        || n.children().filter(|c| !c.is_token()).any(operand_effects)
}

type R<T> = Result<T, Box<Diagnostic>>;
pub(crate) mod deed_records;
mod match_arms;
mod match_enum;
mod permission_fields;
mod permission_flow;
mod proof_exports;
mod proof_sites;
pub(crate) use proof_sites::Markers as SourceMarkers;

/// Erased source statements are checked at the boundary where runtime lowering
/// encountered them. This map is private compiler data, not core evidence.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) enum PatternNames {
    Cases(Vec<(String, u32)>),
    ScalarEquality(Vec<u32>),
    NestedCases {
        payload: String,
        names: Vec<(String, u32)>,
    },
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct CallWitnesses {
    pub arguments: Vec<u32>,
    pub written_requirement: bool,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) enum ProofEvent {
    MatchNames(PatternNames),
    Statement(u32),
    CaptureArgument(u32),
    CharterRequirement(u32),
    CallProofs {
        call: Box<RVal>,
        proofs: CallWitnesses,
    },
    Export {
        statement: u32,
        value: u32,
        target: u32,
    },
    Enter {
        parent: u32,
        scope: u32,
    },
    Leave(u32),
    Return,
    Fork(u32),
    Arm(u32, bool),
    EnumArm(u32, String),
    Join(u32),
    LoopEntry {
        node: u32,
        owner: u32,
    },
    LoopHead(u32),
    LoopExit(u32),
    LoopJump {
        node: u32,
        backedge: bool,
    },
    Locate(u32),
    EndLocation(u32),
}
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub(crate) struct ProofSites {
    pub events: Vec<(
        proverb_core::typed_postcondition::control::Boundary,
        ProofEvent,
    )>,
    pub captures: std::collections::BTreeSet<u32>,
    pub match_names: BTreeMap<Vec<usize>, PatternNames>,
    pub locals: HashMap<u32, String>,
    pub origins: Vec<(std::ops::Range<usize>, Span)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct CharterSite {
    pub marker: String,
    pub source: u32,
    // IDs are private to the lowered body and omit the root scope.
    pub scopes: Vec<u32>,
    #[serde(default)]
    pub snapshots: Vec<CharterSnapshot>,
    #[serde(default)]
    pub snapshot_binding: Option<u32>,
    #[serde(default)]
    pub runtime: Option<RuntimeDeedSite>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) enum RuntimeDeedSite {
    Call(Place, Vec<Arg>),
    Return,
    RecordConstruct(u32),
    RecordDestruct(u32),
    RecordMove { source: u32, destination: u32 },
    RecordAlias { source: u32, destination: u32 },
    LogicalAlias(u32),
    DeedFieldAlias(u32),
    ReleaseDeedFieldAlias(u32),
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct CharterSnapshot {
    pub source: u32,
    pub local: String,
    pub ty: CTy,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct LoweredFunction {
    pub definition: FnDecl,
    pub uses_never: bool,
    #[serde(default)]
    pub uses_guard_storage: bool,
    pub literals: Vec<proverb_core::StaticDecl>,
    pub proofs: ProofSites,
    pub source_scopes: Option<SourceMarkers>,
    #[serde(default)]
    pub charter_sites: Vec<CharterSite>,
}

/// A construct not elaborated yet, as an error of this module.
fn ny(at: Span, label: &str, what: &str) -> Box<Diagnostic> {
    Box::new(not_yet(at, label, what))
}

fn reject_unvisited_proofs(
    resolved: &Resolved,
    checked: &Checked,
    body: &Body,
    file: FileId,
    nodes: &[Node<'_>],
) -> R<()> {
    fn first<'n>(
        resolved: &Resolved,
        checked: &Checked,
        body: &Body,
        file: FileId,
        node: Node<'n>,
    ) -> Option<Node<'n>> {
        if node.kind() == K::FnItem {
            return None;
        }
        if crate::logic::runtime_proof_statement(resolved, checked, Some(body), file, node)
            || matches!(node.kind(), K::ProveExpr | K::UnfoldExpr)
        {
            return Some(node);
        }
        node.children()
            .filter(|n| !n.is_token())
            .find_map(|n| first(resolved, checked, body, file, n))
    }
    if let Some(node) = nodes
        .iter()
        .copied()
        .find_map(|n| first(resolved, checked, body, file, n))
    {
        return Err(ny(
            node.span(),
            "this proof is not reached",
            "a proof statement in unreachable source",
        ));
    }
    Ok(())
}

/// What is needed to turn a type into the core's.
pub(crate) struct Types<'a> {
    pub never_type_used: &'a std::sync::OnceLock<()>,
    pub sigs: &'a Sigs,
    pub names: &'a Names,
    pub local: Option<&'a proverb_types::ty::Interner>,
    pub parameters: &'a [proverb_types::Generic],
}

impl Types<'_> {
    /// Resolve the trait receiver and ordinary arguments of a selected method.
    /// Its caller supplies any logical arguments in the relevant representation.
    pub(crate) fn member_target(
        &self,
        f: &FnSig,
        types: &[CTy],
        indices: Vec<Term>,
        at: Span,
    ) -> R<Option<proverb_core::CallTarget>> {
        use proverb_core::{CallTarget, TraitApplication};
        if let Some(id) = f.trait_owner {
            let tr = &self.sigs.traits[&id];
            let outer = 1 + tr
                .generics
                .iter()
                .filter(|p| p.kind == GenericKind::Type)
                .count();
            if types.len() < outer || indices.len() != 1 + tr.generics.len() - outer {
                return Err(ny(at, "here", "a trait call with incomplete arguments"));
            }
            return Ok(Some(CallTarget::Member(
                Box::new(TraitApplication {
                    name: self.names.items[&id].clone(),
                    receiver: types[0].clone(),
                    types: types[1..outer].to_vec(),
                    indices,
                }),
                f.name.clone(),
                types[outer..].to_vec(),
                vec![],
            )));
        }
        if let Some(id) = f.owner {
            let d = &self.sigs.impls[id.0 as usize];
            if let Some((Def::Item(tr), _)) = &d.interface {
                if d.generics
                    .iter()
                    .any(|parameter| parameter.kind != GenericKind::Type)
                {
                    return Err(ny(
                        at,
                        "called here",
                        "a member of an indexed implementation",
                    ));
                }
                let lw = Types {
                    never_type_used: self.never_type_used,
                    sigs: self.sigs,
                    names: self.names,
                    local: None,
                    parameters: &f.generics,
                };
                let subst = proverb_core::generics::substitute::Substitution {
                    types: f
                        .generics
                        .iter()
                        .filter(|g| g.kind == GenericKind::Type)
                        .map(|g| g.name.clone())
                        .zip(types.iter().cloned())
                        .collect(),
                    ..Default::default()
                };
                let receiver = lw
                    .core_ty(d.self_ty)
                    .ok_or_else(|| ny(at, "here", "this implementation receiver"))?;
                let args = d
                    .interface_args
                    .as_ref()
                    .ok_or_else(|| ny(at, "here", "logical trait arguments"))?;
                let args = args
                    .iter()
                    .map(|t| {
                        lw.core_ty(*t)
                            .map(|t| subst.ty(&t))
                            .ok_or_else(|| ny(at, "here", "this trait argument"))
                    })
                    .collect::<R<Vec<_>>>()?;
                return Ok(Some(CallTarget::Member(
                    Box::new(TraitApplication {
                        name: self.names.items[tr].clone(),
                        receiver: subst.ty(&receiver),
                        types: args,
                        indices: vec![],
                    }),
                    f.name.clone(),
                    types[d.generics.len()..].to_vec(),
                    vec![],
                )));
            }
        }
        Ok(None)
    }

    fn kind(&self, t: Ty) -> Kind {
        match self.local {
            Some(local) => View {
                global: &self.sigs.interner,
                local,
            }
            .kind(t),
            None => self.sigs.interner.global_kind(t),
        }
    }

    fn list(&self, l: proverb_types::List) -> Vec<Ty> {
        match self.local {
            Some(local) => View {
                global: &self.sigs.interner,
                local,
            }
            .list(l)
            .to_vec(),
            None => self.sigs.interner.global_list(l).to_vec(),
        }
    }
    fn list_empty(&self, l: proverb_types::List) -> bool {
        match self.local {
            Some(local) => View {
                global: &self.sigs.interner,
                local,
            }
            .list(l)
            .is_empty(),
            None => self.sigs.interner.global_list(l).is_empty(),
        }
    }

    fn arguments(&self, parameters: &[Generic], args: &[Ty]) -> Option<(Vec<CTy>, Vec<Term>)> {
        if parameters.len() != args.len() {
            return None;
        }
        let mut ordinary = Vec::new();
        let mut indices = Vec::new();
        for (parameter, &arg) in parameters.iter().zip(args) {
            if parameter.kind == GenericKind::Type {
                ordinary.push(self.core_ty(arg)?);
            } else {
                let key = match self.kind(arg) {
                    Kind::Param(index) => {
                        let binder = self.parameters.get(index as usize)?;
                        if parameter.opaque_index.is_none()
                            || parameter.opaque_index != binder.opaque_index
                        {
                            return None;
                        }
                        binder.name.clone()
                    }
                    Kind::ScopedIndex(scope, opaque) if parameter.opaque_index == Some(opaque) => {
                        crate::permissions::scope_key(scope)
                    }
                    Kind::LocalIndex(decl, opaque) if parameter.opaque_index == Some(opaque) => {
                        charter::local_index_name(decl)
                    }
                    _ => return None,
                };
                indices.push(Term::Var(key));
            }
        }
        Some((ordinary, indices))
    }

    pub(crate) fn sealed_ref_field(&self, ty: Ty) -> Option<CTy> {
        let Kind::Std(proverb_types::Std::Ptr, args) = self.kind(ty) else {
            return None;
        };
        let args = self.list(args);
        let [pointee] = args.as_slice() else {
            return None;
        };
        Some(CTy::Ptr(Box::new(self.core_ty(*pointee)?)))
    }

    /// The core's type for a type, if the slice covers it.
    pub fn core_ty(&self, t: Ty) -> Option<CTy> {
        match self.kind(t) {
            Kind::Int(t @ (IntTy::Usize | IntTy::Isize)) => {
                Some(CTy::TargetInt(t.bits(self.sigs.target), t.signed()))
            }
            Kind::Int(t) => Some(if t.signed() {
                CTy::SInt(t.bits(self.sigs.target))
            } else {
                CTy::Int(t.bits(self.sigs.target))
            }),
            Kind::Bool => Some(CTy::Bool),
            Kind::Str => Some(CTy::Str),
            Kind::Array(elem, Some(len)) => {
                let Kind::ConstLen(len) = self.kind(len) else {
                    return None;
                };
                if len > u64::from(u32::MAX) {
                    return None;
                }
                Some(CTy::Array(Box::new(self.core_ty(elem)?), len))
            }
            Kind::Slice(elem) => Some(CTy::Slice(Box::new(self.core_ty(elem)?))),
            Kind::Char => Some(CTy::Char),
            Kind::Float(w) => Some(CTy::Float(u32::from(w))),
            Kind::Std(proverb_types::Std::Alive, args) => {
                let args = self.list(args);
                let [key] = args.as_slice() else { return None };
                let name = match self.kind(*key) {
                    Kind::Param(index) => self
                        .parameters
                        .get(index as usize)
                        .filter(|p| p.opaque_index.is_some())?
                        .name
                        .clone(),
                    Kind::ScopedIndex(scope, _) => crate::permissions::scope_key(scope),
                    _ => return None,
                };
                Some(proverb_core::intrinsics::alive(Term::Var(name)))
            }
            Kind::Tuple(l) if self.list_empty(l) => Some(CTy::Unit),
            Kind::Never => {
                self.never_type_used.get_or_init(|| ());
                Some(CTy::Named(crate::NEVER_ENUM.into()))
            }
            Kind::Param(i) => self
                .parameters
                .get(i as usize)
                .filter(|p| p.kind == GenericKind::Type)
                .map(|p| CTy::Param(p.name.clone())),
            Kind::Associated(id, token, l) => {
                let associated = self
                    .sigs
                    .traits
                    .get(&id)?
                    .associated
                    .iter()
                    .find(|a| a.token == token)?;
                if associated.indexed || associated.logical {
                    return None;
                }
                let parts = self.list(l);
                Some(CTy::Assoc(
                    self.names.items.get(&id)?.clone(),
                    Box::new(self.evidence_ty(*parts.first()?)?),
                    parts[1..]
                        .iter()
                        .map(|t| self.core_ty(*t))
                        .collect::<Option<_>>()?,
                    vec![],
                    associated.name.clone(),
                    vec![],
                ))
            }
            Kind::Adt(id, l) => {
                if self.names.deed_records.contains(&id) {
                    return None;
                }
                self.adt_core_ty(id, l)
            }
            _ => None,
        }
    }

    pub(crate) fn evidence_ty(&self, ty: Ty) -> Option<CTy> {
        if let Kind::Adt(item, arguments) = self.kind(ty)
            && self.names.erased_permission_heads.contains(&item)
        {
            let args = self
                .list(arguments)
                .into_iter()
                .map(|ty| self.evidence_ty(ty))
                .collect::<Option<_>>()?;
            return Some(CTy::Apply(
                self.names.items.get(&item)?.clone(),
                args,
                vec![],
            ));
        }
        self.core_ty(ty)
    }

    fn adt_core_ty(&self, id: ItemId, arguments: proverb_types::ty::List) -> Option<CTy> {
        let name = self.names.items.get(&id)?.clone();
        let parameters = &self.sigs.adts[&id].generics;
        if parameters.is_empty() {
            Some(CTy::Named(name))
        } else {
            let (ordinary, indices) = self.arguments(parameters, &self.list(arguments))?;
            Some(CTy::Apply(name, ordinary, indices))
        }
    }

    pub fn application(
        &self,
        b: &proverb_types::items::TraitApplication,
    ) -> Option<proverb_core::TraitApplication> {
        let declaration = self.sigs.traits.get(&b.interface)?;
        let (types, indices) = if declaration.generics.iter().any(charter::ledger_generic) {
            if b.arguments.len() != declaration.generics.len() {
                return None;
            }
            let mut types = Vec::new();
            let mut indices = Vec::new();
            for (formal, argument) in declaration.generics.iter().zip(&b.arguments) {
                if charter::ledger_generic(formal) {
                    let Kind::Param(index) = self.kind(*argument) else {
                        return None;
                    };
                    let parameter = self.parameters.get(index as usize)?;
                    if !charter::ledger_generic(parameter) {
                        return None;
                    }
                    indices.push(Term::Var(parameter.name.clone()));
                } else {
                    types.push(self.core_ty(*argument)?);
                }
            }
            (types, indices)
        } else {
            (
                b.arguments
                    .iter()
                    .map(|t| self.core_ty(*t))
                    .collect::<Option<_>>()?,
                vec![],
            )
        };
        Some(proverb_core::TraitApplication {
            name: self.names.items.get(&b.interface)?.clone(),
            receiver: self.evidence_ty(b.receiver)?,
            types,
            indices,
        })
    }
    /// Whether a value of the type is used by value any number of times.
    fn copy(&self, t: Ty) -> bool {
        self.copy_with(t, &|i| {
            self.parameters.get(i as usize).is_some_and(|p| p.copy)
        })
    }

    /// Evaluate Copy for a declaration type in its own parameter environment.
    fn copy_with(&self, t: Ty, parameter: &impl Fn(u32) -> bool) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_) | Kind::Never => true,
            Kind::Tuple(l) => self.list_empty(l),
            Kind::Array(elem, _) => self.copy_with(elem, parameter),
            Kind::Param(i) => parameter(i),
            Kind::Associated(id, token, _) => self
                .sigs
                .traits
                .get(&id)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == token))
                .is_some_and(|a| a.copy),
            Kind::Adt(id, l) => {
                let adt = &self.sigs.adts[&id];
                adt.copy
                    && self
                        .list(l)
                        .into_iter()
                        .zip(&adt.generics)
                        .all(|(t, p)| !p.copy || self.copy_with(t, parameter))
            }
            _ => false,
        }
    }

    /// Whether a value of the type needs nothing done at the end of its life.
    pub fn plain(&self, t: Ty) -> bool {
        self.plain_in(t, &mut Vec::new())
    }

    /// `plain`, with the declarations being walked: a declaration that
    /// reaches itself again adds nothing to its own answer. Only a type
    /// that holds itself inline does, and type checking rejects that
    /// (`types.decl.finite`); this keeps the walk finite regardless.
    fn plain_in(&self, t: Ty, walking: &mut Vec<ItemId>) -> bool {
        match self.kind(t) {
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Never | Kind::Float(_) => true,
            Kind::Tuple(l) => self.list_empty(l),
            Kind::Array(elem, _) => self.plain_in(elem, walking),
            Kind::Adt(id, _) if walking.contains(&id) => true,
            Kind::Adt(id, _) => {
                let Some(a) = self.sigs.adts.get(&id) else {
                    return false;
                };
                walking.push(id);
                let plain = !a.not_discard
                    && a.fields
                        .iter()
                        .all(|f| f.logical || self.plain_in(f.ty, walking))
                    && a.variants
                        .iter()
                        .all(|v| v.payload.iter().all(|p| self.plain_in(*p, walking)));
                walking.pop();
                plain
            }
            _ => false,
        }
    }
}

struct Lw<'a> {
    current: FnId,
    resolved: &'a Resolved,
    checked: &'a Checked,
    tys: Types<'a>,
    body: &'a Body,
    file: FileId,
    text: &'a str,
    /// the statements of each block being written, innermost last
    blocks: Vec<Vec<Stmt>>,
    text_literals: FastMap<u32, proverb_core::StaticDecl>,
    /// the core names declared in each block, for `end`
    scopes: Vec<Vec<String>>,
    /// Erased owners, paired with the index of their source scope.
    logical_record_scopes: Vec<(usize, u32)>,
    /// each loop being written: its label and how many scopes are outside it
    loops: Vec<(String, usize)>,
    /// the core name of each local, by its declaring deed
    names: HashMap<u32, String>,
    /// Arm-local copies and shared holds introduced when their guard is reached.
    guard_bindings: HashMap<u32, Vec<match_arms::GuardBinding>>,
    borrowed_arms: HashMap<u32, match_arms::ArmBorrow<'a>>,
    guard_restores: HashMap<u32, Vec<match_enum::GuardRestore>>,
    uses_guard_storage: bool,
    taken: FastSet<String>,
    next: u32,
    /// each local declared with no value: whether it has one yet, on the
    /// path being written (`values.local`)
    deferred: HashMap<u32, Given>,
    /// how many loops are around each local declared with no value
    deferred_depth: HashMap<u32, usize>,
    /// the places that are open, on the path being written (`values.open`)
    opened: Opened,
    /// the `&mut` parameters, by core name (`values.open.borrowed`)
    borrowed: Vec<String>,
    /// the `&` parameters, by core name: nothing is moved out of them
    shared: Vec<String>,
    /// the aliases in force, in the order they were bound (`values.alias`)
    aliases: Vec<Alias>,
    indexed_locals: HashMap<String, CTy>,
    ended_locals: FastSet<String>,
    /// The place states and available permissions at loop boundaries.
    flows: Vec<LoopFlow>,
    /// the name in the source of each core name, for messages
    shown: HashMap<String, String>,
    /// Root-block proof statements selected for checked certificate generation.
    logical_rewrites: FastSet<u32>,
    proof_markers: proof_sites::Markers,
    captured_arguments: std::collections::BTreeSet<u32>,
    pending_call_proofs: Option<(u32, CallWitnesses)>,
    call_unit_temporaries: Vec<String>,
    proof_scopes: Vec<u32>,
    proof_loops: Vec<u32>,
    proof_root: Option<u32>,
    typed_proofs: bool,
    proof_origins: Vec<(std::ops::Range<usize>, Span)>,
    charter_sites: Option<Vec<CharterSite>>,
    runtime_deed_result: Option<RuntimeResult>,
    charter_snapshot_uses: FastSet<u32>,
    discard_evidence: HashMap<Ty, bool>,
    /// The logical context for source permission transfers.
    charter_permissions: Vec<Param>,
    tracks_permissions: bool,
    /// Permission operands already evaluated for calls with remaining arguments.
    argument_permissions: Vec<proverb_core::LArg>,
}

/// An alias, `let x = &p;` or `let x = &mut p;` (`values.alias`): in the
/// core, a hold of the place `p` (`core.check.alias`), released at the end
/// of its block and before every way out of it. The core rejects a use of
/// the place against the hold; elaboration finds it first, to say where.
#[derive(Clone, Debug)]
struct Alias {
    /// the name the hold binds
    core: String,
    /// the place held: a local, a field of one, or a field of an alias
    place: Place,
    mode: Mode,
    /// how many scopes are open where it is bound: it lasts until the
    /// innermost of them closes
    depth: usize,
    /// the name, and the place as the source writes it
    name: String,
    shown: String,
    /// the binding
    at: Span,
    lifetime: Option<LifetimeScope>,
    deed_field: Option<(u32, u32)>,
    borrowed_permission: Option<String>,
    temporary: bool,
    guard_binding: bool,
}

#[derive(Clone, Debug)]
struct LifetimeScope {
    key: String,
    token: String,
    reference: String,
    exit: proverb_core::CallTarget,
}

/// What a use does to a place: reads it, or changes it by assigning,
/// moving out of or borrowing it by `&mut`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Use {
    Read,
    Change,
}

/// The local or alias a place of the core is in.
fn root(p: &Place) -> &str {
    match p {
        Place::Loc(x) | Place::Field(x, _) => x,
        Place::Stat(x) => x,
        Place::Elem(r, _) | Place::Range(r, _, _) => r.name(),
    }
}

/// Whether two places of the core share storage: a local and any field of
/// it, a field and itself (`core.check.apart`).
fn overlaps(a: &Place, b: &Place) -> bool {
    match (a, b) {
        (Place::Field(x, f), Place::Field(y, g)) => x == y && f == g,
        _ => root(a) == root(b),
    }
}

/// A field name that stands for the whole of an alias moved out, in the
/// open places: the place is then moved-out, not open.
const WHOLE: &str = "";

/// The struct places that are open (`values.open`), by core name: for each,
/// the fields moved out of it and where. A place whose fields all hold
/// values is closed wherever paths meet, so only a moved field keeps one
/// open there.
type Opened = BTreeMap<String, BTreeMap<String, Span>>;

#[derive(Default)]
struct LoopFlow {
    opened_at_head: Opened,
    opened_at_exits: Vec<Opened>,
    permissions_at_head: Vec<Param>,
    permissions_at_exit: Option<Vec<Param>>,
}

/// A field moved out of a place in one state and not in the other: the
/// place, the field, and where it was moved.
fn differ(a: &Opened, b: &Opened) -> Option<(String, String, Span)> {
    let one_way = |a: &Opened, b: &Opened| {
        a.iter().find_map(|(x, fields)| {
            fields.iter().find_map(|(f, at)| {
                let elsewhere = b.get(x).is_some_and(|m| m.contains_key(f));
                (!elsewhere).then(|| (x.clone(), f.clone(), *at))
            })
        })
    };
    one_way(a, b).or_else(|| one_way(b, a))
}

/// Whether a local declared with no value has been given one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    No,
    /// at this assignment
    Yes(Span),
    /// on some paths here and not on others
    Some(Span),
}

/// The states of the locals after branches that meet: a branch that does
/// not reach the meeting does not count.
fn meet(states: Vec<HashMap<u32, Given>>) -> Option<HashMap<u32, Given>> {
    let mut it = states.into_iter();
    let mut out = it.next()?;
    for other in it {
        for (k, v) in out.iter_mut() {
            let w = other.get(k).copied().unwrap_or(Given::No);
            *v = match (*v, w) {
                (Given::Yes(a), Given::Yes(_)) => Given::Yes(a),
                (Given::No, Given::No) => Given::No,
                (Given::Yes(s) | Given::Some(s), _) | (_, Given::Yes(s) | Given::Some(s)) => {
                    Given::Some(s)
                }
            };
        }
    }
    Some(out)
}

fn is_expr_kind(k: K) -> bool {
    !k.is_token()
        && !matches!(
            k,
            K::Error | K::Args | K::MatchArm | K::FieldInit | K::PathSeg | K::GenericArgs
        )
        && !matches!(
            k,
            K::WildPat
                | K::IdentPat
                | K::LitPat
                | K::RefPat
                | K::TuplePat
                | K::PathPat
                | K::TupleStructPat
                | K::StructPat
                | K::RestPat
                | K::WitnessPat
        )
        && !matches!(
            k,
            K::PathType
                | K::RefType
                | K::ProofType
                | K::ArrayType
                | K::SliceType
                | K::TupleType
                | K::FnType
                | K::ClosureType
                | K::NeverType
                | K::ArrowType
                | K::QualifiedType
        )
}

fn exprs(n: Node<'_>) -> Vec<Node<'_>> {
    n.children().filter(|c| is_expr_kind(c.kind())).collect()
}

/// The last character of a construct: where its paths meet.
fn last_deed(n: Node<'_>) -> Span {
    last_deed_of(n.span())
}

fn last_deed_of(s: Span) -> Span {
    Span {
        start: s.end.saturating_sub(1).max(s.start),
        end: s.end,
    }
}

/// The closing brace of a block: where control leaves it at its end.
fn block_end(b: Node<'_>) -> Span {
    b.children()
        .filter(|c| c.kind() == K::RBrace)
        .last()
        .map_or(b.span(), |c| c.span())
}

fn first_expr(n: Node<'_>) -> Option<Node<'_>> {
    n.children().find(|c| is_expr_kind(c.kind()))
}

/// The name tokens of a path's segments.
fn segments(path: Node<'_>) -> Vec<Node<'_>> {
    path.children()
        .filter(|c| c.kind() == K::PathSeg)
        .filter_map(|seg| {
            seg.children()
                .find(|c| matches!(c.kind(), K::Ident | K::SelfLower | K::SelfUpper))
        })
        .collect()
}

pub(crate) fn function(
    resolved: &Resolved,
    checked: &Checked,
    names: &Names,
    id: FnId,
    f: &FnSig,
    body: &Body,
    typed_contract: bool,
) -> R<LoweredFunction> {
    let world = &resolved.world;
    let file = world.file(f.file);
    let tree = &file.parsed.tree;
    let decl = tree.node(f.node);
    let extended;
    let parameters = if f.logical_results.is_empty() {
        &f.generics
    } else {
        extended = [f.generics.as_slice(), &f.logical_results].concat();
        &extended
    };
    let never_type_used = std::sync::OnceLock::new();
    let tys = Types {
        never_type_used: &never_type_used,
        sigs: &checked.sigs,
        names,
        local: Some(&body.local),
        parameters,
    };
    let member = f.trait_owner.is_some()
        || f.owner
            .is_some_and(|i| checked.sigs.impls[i.0 as usize].interface.is_some());
    if !f.unit_needs.is_empty()
        && (f.logic
            || f.owner.is_some()
            || member
            || decl.child(K::Extern).is_some()
            || f.ret_mode != Mode::Val
            || names.deed_steps.contains(&id.0))
    {
        return Err(ny(
            decl.span(),
            "this contract",
            "unit inputs on this kind of function",
        ));
    }
    let ordinary_permissions = names
        .ordinary_permissions
        .get(&id)
        .copied()
        .unwrap_or_default();
    if (ordinary_permissions.inputs != 0 || ordinary_permissions.output)
        && (f.owner.is_some() || f.trait_owner.is_some() || decl.child(K::Extern).is_some())
    {
        return Err(ny(
            decl.span(),
            "these permissions",
            "ordinary permission arguments or results on a foreign function or method",
        ));
    }
    if f.permission_step
        && (f.owner.is_some()
            || f.trait_owner.is_some()
            || ordinary_permissions.inputs != f.params.len()
            || !f.logical_results.is_empty()
            || (!ordinary_permissions.output
                && !matches!(checked.sigs.interner.global_kind(f.ret), Kind::Tuple(parts)
                if checked.sigs.interner.global_list(parts).is_empty()))
            || !permission_flow::keys_from_needs(names, id, &f.generics))
    {
        return Err(ny(
            decl.span(),
            "this permission step",
            "a permission step without a unit result and lifetime keys fixed by its needs",
        ));
    }
    // Owned permission locals can come from a field or a call result.
    let can_receive_permission = names.has_permission_fields || !names.lifetime_gives.is_empty();
    let transfers_permissions = !names.lifetime_bindings.contains_key(&id)
        && (permission_flow::transfers(names, id)
            || ordinary_permissions.inputs != 0
            || can_receive_permission
                && decl.child(K::Block).is_some_and(|block| {
                    body.locals.iter().any(|(decl, local)| {
                        (block.index()..block.end_index()).contains(decl)
                            && matches!(tys.kind(local.ty), Kind::Std(proverb_types::Std::Alive, _))
                    })
                }));
    if transfers_permissions && let Some(block) = decl.child(K::Block) {
        permission_flow::check_control_flow(block, !f.permission_step)?;
    }
    let tracks_permissions = f.permission_step || transfers_permissions;
    let runtime_deed_fn = !f.permission_step && names.deed_steps.contains(&id.0);
    if f.generics.iter().any(|p| {
        p.kind != GenericKind::Type
            && (member || p.opaque_index.is_none())
            && !(runtime_deed_fn && charter::ledger_generic(p))
    }) {
        return Err(ny(
            f.name_span,
            "a generic function",
            "a function with const or logical generic parameters",
        ));
    }
    if let Some(span) =
        crate::pending_bounds(resolved, f.file, decl, true, &f.generics, runtime_deed_fn)
    {
        return Err(ny(
            span,
            "this bound",
            "a generic declaration with trait or associated-type requirements",
        ));
    }
    if let Some(owner) = f.owner {
        let owner = &checked.sigs.impls[owner.0 as usize];
        let decl = resolved.world.file(owner.file).parsed.tree.node(owner.node);
        if let Some(span) =
            crate::pending_bounds(resolved, owner.file, decl, true, &owner.generics, false)
        {
            return Err(ny(
                span,
                "this bound",
                "a generic implementation with trait or associated-type requirements",
            ));
        }
    }
    let has_record_contract = !f.record_needs.is_empty() || !f.record_gives.is_empty();
    let has_index_requirement =
        runtime_deed_fn && charter::has_index_requirement(resolved, f, decl);
    let runtime_deed_result = if runtime_deed_fn {
        if (f.owner.is_some() && !member)
            || f.generics.iter().any(|p| {
                p.kind != GenericKind::Type
                    && !charter::contract_ledger_generic(f, p, has_index_requirement)
            })
            || decl.child(K::Extern).is_some()
            || f.ret_mode != Mode::Val
        {
            return Err(ny(
                f.name_span,
                "this signature",
                "a runtime deed function of this form",
            ));
        }
        Some(charter::runtime_result(resolved, checked, f)?)
    } else {
        None
    };
    let logical_parameters = if runtime_deed_fn && (has_record_contract || has_index_requirement) {
        f.generics
            .iter()
            .filter(|parameter| parameter.kind == GenericKind::Logical)
            .map(|parameter| parameter.name.clone())
            .collect()
    } else {
        crate::logical_parameters(&f.generics)
    };
    let mut has_charter_sites = runtime_deed_result.is_some()
        || !names.deed_records.is_empty() && body.locals.values().any(|local| {
            matches!(tys.kind(local.ty), Kind::Adt(id, _) if names.deed_records.contains(&id))
        });
    // Only bindings referenced by a permission step call need a ledger entry.
    let mut charter_snapshot_uses = FastSet::default();
    if !names.deed_steps.is_empty() {
        let uses = &resolved.files[f.file.0 as usize].uses;
        for (&position, call) in &body.calls {
            if !names.deed_steps.contains(&call.function.0) {
                continue;
            }
            has_charter_sites = true;
            let end = tree.node(position).end_index();
            let start = uses.partition_point(|usage| usage.at < position);
            for usage in uses[start..].iter().take_while(|usage| usage.at < end) {
                if let Def::Local(local) = usage.def {
                    charter_snapshot_uses.insert(local.decl);
                }
            }
        }
    }
    let mut lw = Lw {
        current: id,
        resolved,
        checked,
        tys,
        body,
        file: f.file,
        text: &file.text,
        blocks: vec![Vec::new()],
        text_literals: FastMap::default(),
        scopes: vec![Vec::new()],
        logical_record_scopes: Vec::new(),
        loops: Vec::new(),
        names: HashMap::default(),
        guard_bindings: HashMap::default(),
        borrowed_arms: HashMap::default(),
        guard_restores: HashMap::default(),
        uses_guard_storage: false,
        taken: logical_parameters.iter().cloned().collect(),
        next: 0,
        deferred: HashMap::default(),
        deferred_depth: HashMap::default(),
        opened: Opened::new(),
        borrowed: Vec::new(),
        shared: Vec::new(),
        aliases: Vec::new(),
        indexed_locals: HashMap::default(),
        ended_locals: FastSet::default(),
        flows: Vec::new(),
        shown: HashMap::default(),
        logical_rewrites: if typed_contract {
            fn collect(
                resolved: &Resolved,
                checked: &Checked,
                body: &Body,
                file: FileId,
                n: Node<'_>,
                selected: &mut FastSet<u32>,
            ) {
                if n.kind() == K::FnItem {
                    return;
                }
                if crate::logic::runtime_proof_statement(resolved, checked, Some(body), file, n) {
                    selected.insert(n.index());
                    if let Some(block) =
                        proof_exports::initializer(resolved, checked, body, file, n)
                    {
                        for child in proof_exports::prefixes(block) {
                            collect(resolved, checked, body, file, child, selected);
                        }
                    }
                } else {
                    for child in n.children().filter(|c| !c.is_token()) {
                        collect(resolved, checked, body, file, child, selected);
                    }
                }
            }
            let mut selected = FastSet::default();
            if let Some(block) = decl.child(K::Block) {
                collect(resolved, checked, body, f.file, block, &mut selected);
            }
            selected
        } else {
            FastSet::default()
        },
        proof_scopes: vec![0],
        proof_loops: vec![],
        proof_root: decl.child(K::Block).map(|n| n.index()),
        typed_proofs: typed_contract,
        proof_markers: proof_sites::Markers::default(),
        captured_arguments: Default::default(),
        pending_call_proofs: None,
        call_unit_temporaries: Vec::new(),
        proof_origins: Vec::new(),
        charter_sites: has_charter_sites.then(Vec::new),
        runtime_deed_result,
        charter_snapshot_uses,
        discard_evidence: HashMap::default(),
        charter_permissions: if tracks_permissions {
            names.lifetime_needs.get(&id).cloned().unwrap_or_default()
        } else {
            Vec::new()
        },
        tracks_permissions,
        argument_permissions: Vec::new(),
    };
    if decl.child(K::Extern).is_some()
        && std::iter::once(f.ret)
            .chain(f.params.iter().map(|p| p.ty))
            .any(|ty| matches!(lw.tys.kind(ty), Kind::Float(_)))
    {
        return Err(ny(
            f.name_span,
            "extern signature",
            "the floating-point C ABI",
        ));
    }
    let mut params = Vec::new();
    if tracks_permissions {
        lw.bind_charter_inputs(decl);
    }
    let core_mode = |m: Mode| match m {
        Mode::Val => proverb_core::Mode::Val,
        Mode::Shr => proverb_core::Mode::Shr,
        Mode::Mut => proverb_core::Mode::Mut,
    };
    if let (Some((mode, tok)), Some(ty)) = (f.receiver, f.written_receiver.or(f.self_ty)) {
        if f.written_receiver.is_some() && Some(ty) != f.self_ty {
            return Err(ny(
                tree.node(tok).span(),
                "this receiver",
                "checking the Deref target of an explicitly typed receiver",
            ));
        }
        let span = tree.node(tok).span();
        let ty = lw.core_ty(ty, span)?;
        let name = lw.declare(tok, "self");
        match mode {
            Mode::Mut => lw.borrowed.push(name.clone()),
            Mode::Shr => lw.shared.push(name.clone()),
            Mode::Val => {}
        }
        params.push(Param {
            name,
            mode: core_mode(mode),
            ty,
        });
    }
    let erase_proofs =
        typed_contract && crate::has_proof_inputs(f) && decl.child(K::Block).is_some();
    for p in &f.params {
        if erase_proofs && p.proof_type.is_some()
            || runtime_deed_result.is_some()
                && !charter::runtime_parameter(resolved, checked, f, p.ty)
        {
            continue;
        }
        let ty = if runtime_deed_result.is_some() {
            lw.runtime_deed_ty(p.ty, p.span)?
        } else {
            lw.core_ty(p.ty, p.span)?
        };
        if matches!(ty, CTy::Perm(..)) {
            lw.names.insert(p.decl, p.name.clone());
            continue;
        }
        let name = lw.declare(p.decl, &p.name);
        match p.mode {
            Mode::Mut => lw.borrowed.push(name.clone()),
            Mode::Shr => lw.shared.push(name.clone()),
            Mode::Val => {}
        }
        params.push(Param {
            name,
            mode: core_mode(p.mode),
            ty,
        });
    }
    for need in &f.unit_needs {
        let name = match tree.node(need.node).child(K::Ident) {
            Some(name) => lw.declare(name.index(), name.text(lw.text)),
            None => lw.fresh_name(),
        };
        match need.mode {
            Mode::Mut => lw.borrowed.push(name.clone()),
            Mode::Shr => lw.shared.push(name.clone()),
            Mode::Val => {}
        }
        params.push(Param {
            name,
            mode: core_mode(need.mode),
            ty: CTy::Unit,
        });
    }
    let ret_span = f.ret_span.unwrap_or(f.name_span);
    let ret = if let Some(shape) = runtime_deed_result {
        match shape.data {
            Some((_, ty)) => lw.runtime_deed_ty(ty, ret_span)?,
            None => CTy::Unit,
        }
    } else if ordinary_permissions.output {
        CTy::Unit
    } else {
        lw.core_ty(f.ret, ret_span)?
    };
    let intrinsic = names.lifetime_bindings.get(&id).copied();
    let projected =
        if f.ret_mode != Mode::Val && !intrinsic.is_some_and(|i| i.lifetime_accessor().is_some()) {
            let unsupported = || {
                ny(
                    ret_span,
                    "returned by a mode",
                    "an accessor, a function that returns by `&` or `&mut`",
                )
            };
            if !Lw::projection_signature(f)
                || (!typed_contract && decl.child(K::Gives).is_some())
                || matches!(ret, CTy::Slice(_) | CTy::Str)
            {
                return Err(unsupported());
            }
            let block = decl.child(K::Block).ok_or_else(unsupported)?;
            Some(lw.projection_body(block, ret_span)?)
        } else {
            None
        };
    // what the function needs and gives, as propositions over its
    // parameters and its result
    let mut needs_p = Vec::new();
    let mut gives_p = Vec::new();
    if let Some(n) = decl.child(K::Needs)
        && !typed_contract
        && runtime_deed_result.is_none()
    {
        lw.contract(n, &mut needs_p)?;
    }
    if let Some(g) = decl.child(K::Gives)
        && !typed_contract
    {
        lw.contract(g, &mut gives_p)?;
    }
    let block = decl.child(K::Block);
    let trusted = block
        .is_none()
        .then(|| decl.child(K::TrustedNote))
        .flatten()
        .and_then(|note| note.child(K::Str))
        .and_then(|reason| proverb_syntax::lex::string_value(reason.text(&file.text)));
    if trusted.is_some() != intrinsic.is_some() {
        let unsupported = if trusted.is_none() {
            "a runtime binding without its required trust declaration"
        } else if resolved.files[f.file.0 as usize]
            .trusted_c_imports
            .contains(&f.node)
        {
            "a trusted C import without a validated runtime binding"
        } else {
            "a trusted declaration without a validated runtime binding"
        };
        return Err(ny(f.name_span, "trusted declaration", unsupported));
    }
    if block.is_none() && f.trait_owner.is_none() && trusted.is_none() {
        return Err(ny(f.name_span, "no body", "a function with no body"));
    }
    if let Some(projection) = projected {
        lw.emit(projection);
    } else if let Some(block) = block {
        let unit = matches!(ret, CTy::Unit);
        let value = if lw.proof_root.is_some() {
            lw.block_return(block)?;
            None
        } else {
            lw.block_value(block)?
        };
        if let Some(v) = value {
            let v = if unit { Operand::Unit } else { v };
            lw.returning(block_end(block))?;
            lw.emit_return(v, block_end(block))?;
        }
    }
    if lw.pending_call_proofs.is_some() {
        return Err(ny(
            decl.span(),
            "here",
            "an explicit proof without its runtime call",
        ));
    }
    if !lw.call_unit_temporaries.is_empty() {
        return Err(ny(
            decl.span(),
            "here",
            "a unit contract temporary without its call",
        ));
    }
    let stmts = lw.blocks.pop().unwrap_or_default();
    if let Some(node) = lw
        .logical_rewrites
        .iter()
        .find(|node| !lw.proof_markers.has_source(**node))
    {
        return Err(ny(
            tree.node(*node).span(),
            "this proof is not reached",
            "a proof statement in unreachable source",
        ));
    }
    let mut match_names = BTreeMap::new();
    let (stripped_body, events, source_scopes) = if typed_contract {
        let stripped = lw
            .proof_markers
            .strip(stmts)
            .map_err(|message| Box::new(crate::codes::core_rejected(decl.span(), &message)))?;
        let mut events = Vec::new();
        let stripped_body = Stmt::Block(stripped.code);
        for site in stripped.sites {
            if let ProofEvent::CaptureArgument(node) = site.event
                && !lw.captured_arguments.contains(&node)
            {
                continue;
            }
            let call = match &site.event {
                ProofEvent::CallProofs { call, .. } => Some(call.as_ref()),
                _ => None,
            };
            let boundary = proof_sites::boundary(&stripped_body, site.path, call)
                .map_err(|message| Box::new(crate::codes::core_rejected(decl.span(), &message)))?;
            if let ProofEvent::MatchNames(names) = site.event {
                match_names.insert(boundary.path, names);
            } else {
                events.push((boundary, site.event));
            }
        }
        for (range, _) in &mut lw.proof_origins {
            *range = stripped.root_offsets[range.start]..stripped.root_offsets[range.end];
        }
        (stripped_body, events, None)
    } else {
        // Runtime cleanup preserves these private lexical markers. Remove them
        // only afterward so source scope cannot be lost by block flattening or
        // tail-return placement. No marker reaches core admission or erasure.
        (Stmt::Block(stmts), vec![], block.map(|_| lw.proof_markers))
    };
    let _ = id;
    let definition = FnDecl {
        trusted,
        intrinsic,
        permission_step: f.permission_step,
        deed_contract: None,
        lresults: crate::logical_parameters(&f.logical_results),
        ret_mode: core_mode(f.ret_mode),
        typed_postcondition: None,
        linkage: crate::linkage(decl, f.vis, &f.name),
        name: names.fns[&id].clone(),
        params,
        lparams: logical_parameters,
        needs: names.lifetime_needs.get(&id).cloned().unwrap_or_default(),
        needs_p,
        ret,
        gives: names
            .lifetime_gives
            .get(&id)
            .into_iter()
            .flatten()
            .map(|give| (give.name.clone(), give.ty.clone()))
            .collect(),
        gives_p,
        body: block.map(|_| stripped_body),
    };
    let proofs = if events.is_empty() {
        ProofSites::default()
    } else {
        ProofSites {
            events,
            captures: lw.captured_arguments,
            match_names,
            locals: lw.names,
            origins: lw.proof_origins,
        }
    };
    let mut literals = lw.text_literals.into_iter().collect::<Vec<_>>();
    literals.sort_unstable_by_key(|(node, _)| *node);
    Ok(LoweredFunction {
        uses_never: never_type_used.get().is_some(),
        uses_guard_storage: lw.uses_guard_storage,
        definition,
        proofs,
        literals: literals.into_iter().map(|(_, literal)| literal).collect(),
        source_scopes,
        charter_sites: lw.charter_sites.unwrap_or_default(),
    })
}

impl<'a> Lw<'a> {
    // ---- bookkeeping ------------------------------------------------------

    fn emit(&mut self, s: Stmt) {
        if let Stmt::Var(name, ty) = &s
            && self.aliases.iter().any(|a| a.lifetime.is_some())
        {
            self.indexed_locals.insert(name.clone(), ty.clone());
        }
        self.blocks.last_mut().expect("a block is open").push(s);
    }

    fn core_ty(&self, t: Ty, at: Span) -> R<CTy> {
        self.tys
            .core_ty(t)
            .ok_or_else(|| ny(at, "of this type", "a value of a type other than `u32`, `bool`, `()` and the program's structs and enums"))
    }

    /// A fresh core name for a local of the source.
    fn declare(&mut self, decl: u32, name: &str) -> String {
        let mut n = name.to_string();
        let mut i = 0;
        while self.taken.contains(&n) {
            i += 1;
            n = format!("{name}_{i}");
        }
        self.taken.insert(n.clone());
        self.names.insert(decl, n.clone());
        if n != name {
            self.shown.insert(n.clone(), name.to_string());
        }
        n
    }

    // ---- open places (`values.open`) ------------------------------------

    /// The name a core name has in the source.
    fn source_name(&self, x: &str) -> String {
        self.shown.get(x).cloned().unwrap_or_else(|| x.to_string())
    }

    /// Open a struct place before a field of it is moved or changed.
    fn open_place(&mut self, x: &str) {
        if !self.opened.contains_key(x) {
            self.emit(Stmt::Unpack(x.to_string()));
            self.opened.insert(x.to_string(), BTreeMap::new());
        }
    }

    /// Close a place that is used as a whole (`values.open.close`): every
    /// field must hold a value.
    fn whole(&mut self, x: &str, at: Span) -> R<()> {
        let Some(moved) = self.opened.get(x) else {
            return Ok(());
        };
        if let Some((f, from)) = moved.iter().next() {
            return Err(Box::new(crate::codes::used_open(
                &self.source_name(x),
                f,
                at,
                *from,
            )));
        }
        self.opened.remove(x);
        self.emit(Stmt::Pack(x.to_string()));
        Ok(())
    }

    /// Close every open place whose fields all hold values, where paths
    /// meet: there only a moved field keeps a place open.
    fn settle(&mut self) {
        self.settle_within(usize::MAX);
    }

    /// `settle`, but a place a field of which is held by an alias bound in
    /// a scope outside `depth` stays open: opening it again would be a use
    /// of the whole against the hold.
    fn settle_within(&mut self, depth: usize) {
        let complete: Vec<String> = self
            .opened
            .iter()
            .filter(|(x, moved)| {
                moved.is_empty()
                    && !self.aliases.iter().any(|a| {
                        a.depth < depth && matches!(&a.place, Place::Field(y, _) if y == *x)
                    })
            })
            .map(|(x, _)| x.clone())
            .collect();
        for x in complete {
            self.opened.remove(&x);
            self.emit(Stmt::Pack(x));
        }
    }

    /// The open places where paths meet: the same on each
    /// (`values.open.join`). `None` if no path reaches the meeting.
    fn agree(&self, at: Span, states: Vec<Opened>) -> R<Option<Opened>> {
        self.agree_at(at, states, false)
    }

    fn agree_at(&self, at: Span, states: Vec<Opened>, again: bool) -> R<Option<Opened>> {
        let mut it = states.into_iter();
        let Some(first) = it.next() else {
            return Ok(None);
        };
        for other in it {
            if let Some((x, f, from)) = differ(&first, &other) {
                return Err(Box::new(crate::codes::moved_on_one_path(
                    &self.source_name(&x),
                    &f,
                    from,
                    at,
                    again,
                )));
            }
        }
        Ok(Some(first))
    }

    /// The open places, leaving out the locals of the scopes from `depth`
    /// in: what a jump out of them carries.
    fn opened_outside(&self, depth: usize) -> Opened {
        let inner: Vec<&String> = self.scopes[depth..].iter().flatten().collect();
        self.opened
            .iter()
            .filter(|(x, _)| !inner.contains(x))
            .map(|(x, m)| (x.clone(), m.clone()))
            .collect()
    }

    /// Before a return: what is held by `&mut` is whole when the borrow ends
    /// (`values.open.borrowed`).
    fn returning(&mut self, at: Span) -> R<()> {
        self.settle();
        for x in &self.borrowed {
            if let Some((f, from)) = self.opened.get(x).and_then(|m| m.iter().next()) {
                return Err(Box::new(crate::codes::not_whole_at_return(
                    &self.source_name(x),
                    f,
                    *from,
                    at,
                )));
            }
        }
        Ok(())
    }

    fn fresh_name(&mut self) -> String {
        let name = loop {
            let n = format!("_t{}", self.next);
            self.next += 1;
            if !self.taken.contains(&n) {
                break n;
            }
        };
        self.taken.insert(name.clone());
        name
    }

    /// A temporary of a type, declared in the current block.
    fn temp(&mut self, ty: CTy) -> String {
        let name = self.fresh_name();
        self.emit(Stmt::Var(name.clone(), ty));
        self.scopes
            .last_mut()
            .expect("a scope is open")
            .push(name.clone());
        name
    }

    fn open(&mut self) {
        self.blocks.push(Vec::new());
        self.scopes.push(Vec::new());
    }

    /// Close a block: its locals leave scope, newest first.
    fn close(&mut self, ended: bool) -> Stmt {
        let scope = self.scopes.pop().unwrap_or_default();
        let depth = self.scopes.len();
        self.aliases.retain(|a| a.depth <= depth);
        for x in &scope {
            self.opened.remove(x);
        }
        let mut stmts = self.blocks.pop().unwrap_or_default();
        while let Some(&(_, binding)) = self
            .logical_record_scopes
            .last()
            .filter(|(scope, _)| *scope == depth)
        {
            self.logical_record_scopes.pop();
            if !ended {
                stmts.push(charter::end_record(binding));
            }
        }
        if !ended {
            for name in scope.into_iter().rev() {
                if !self.ended_locals.remove(&name) {
                    stmts.push(Stmt::End(name));
                }
            }
        }
        Stmt::Block(stmts)
    }

    /// `end` for the locals of every scope from `depth` in, before a jump
    /// out of them.
    fn end_from(&mut self, depth: usize) {
        let records: Vec<_> = self
            .logical_record_scopes
            .iter()
            .rev()
            .take_while(|(scope, _)| *scope >= depth)
            .map(|&(_, binding)| binding)
            .collect();
        for binding in records {
            self.emit(charter::end_record(binding));
        }
        let names: Vec<String> = self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev().cloned())
            .collect();
        for n in names {
            if self.aliases.iter().filter(|a| a.depth > depth).any(|a| {
                a.lifetime
                    .as_ref()
                    .is_some_and(|scope| self.local_mentions(&n, &scope.key))
            }) {
                continue;
            }
            self.emit(Stmt::End(n));
        }
    }

    fn ty_of(&self, n: Node<'_>) -> R<Ty> {
        self.body
            .exprs
            .get(&n.index())
            .copied()
            .ok_or_else(|| ny(n.span(), "here", "an expression whose type was not found"))
    }

    fn def(&self, tok: Node<'_>) -> Option<Def> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        uses.binary_search_by_key(&tok.index(), |u| u.at)
            .ok()
            .map(|i| uses[i].def)
    }

    fn local_of(&self, path: Node<'_>) -> Option<u32> {
        let names = segments(path);
        if names.len() != 1 {
            return None;
        }
        match self.def(names[0]) {
            Some(Def::Local(l)) if l.kind != LocalKind::Generic => Some(l.decl),
            _ => None,
        }
    }

    // ---- aliases (`values.alias`) -------------------------------------------

    fn alias_of(&self, core: &str) -> Option<&Alias> {
        self.aliases.iter().find(|a| a.core == core)
    }

    /// A use of a place against the aliases in force
    /// (`values.alias.exclusive`): while a `&mut` alias lasts, no place that
    /// overlaps its place is used but through it; while a `&` alias lasts,
    /// such a place is read and not changed. A use through an alias is a use
    /// of the alias's own name, which overlaps no other alias's place but
    /// one made through it.
    fn check_use(&self, place: &Place, kind: Use, at: Span) -> R<()> {
        for a in &self.aliases {
            if !overlaps(place, &a.place) {
                continue;
            }
            if a.mode == Mode::Mut || kind == Use::Change {
                if a.guard_binding {
                    return Err(ny(
                        at,
                        "the payload is needed if this guard fails",
                        "changing or moving a non-Copy payload in a match guard",
                    ));
                }
                let used = &self.text[at.start as usize..at.end as usize];
                return Err(Box::new(crate::codes::overlaps_alias(
                    used,
                    &a.name,
                    &a.shown,
                    a.mode,
                    kind == Use::Change,
                    at,
                    a.at,
                )));
            }
        }
        Ok(())
    }

    /// What holds a place by `&`, so that nothing is moved out of it: an
    /// alias by `&`, or a parameter taken by `&`. In words, with where the
    /// alias is bound.
    fn held_by_shared(&self, place: &Place) -> Option<(String, Option<Span>)> {
        let x = root(place);
        if let Some(a) = self.alias_of(x) {
            return (a.mode == Mode::Shr)
                .then(|| (format!("`{}`, an alias by `&`", a.name), Some(a.at)));
        }
        self.shared.iter().any(|p| p == x).then(|| {
            (
                format!("`{}`, a parameter taken by `&`", self.source_name(x)),
                None,
            )
        })
    }

    /// `let x = &p;`, `let x = &mut p;`: `x` names the place `p` to the end
    /// of the block, a hold of `p` in the core (`core.check.alias`). The
    /// place is a local or a field of one, so it has no index to evaluate.
    fn bind_alias(&mut self, pat: Node<'a>, init: Node<'a>) -> R<()> {
        let name_tok = pat
            .child(K::Ident)
            .ok_or_else(|| ny(pat.span(), "here", "this alias"))?;
        if pat.children().any(|c| !c.is_token()) {
            return Err(ny(pat.span(), "here", "an alias with a pattern"));
        }
        let inner = first_expr(init).ok_or_else(|| ny(init.span(), "here", "this alias"))?;
        let requested = if init.child(K::Mut).is_some() {
            Mode::Mut
        } else {
            Mode::Shr
        };
        if self.ordinary_projection(inner) == Some(requested) {
            let name = name_tok.text(self.text);
            let core = self.declare(name_tok.index(), name);
            return self.hold_projection(inner, core, name.to_owned());
        }
        if let Some((_, result_mode)) = self.reference_accessor(inner) {
            if requested == Mode::Mut && result_mode == proverb_core::Mode::Shr {
                return Err(ny(
                    init.span(),
                    "a shared reference",
                    "an exclusive borrow through a shared reference",
                ));
            }
            if (requested == Mode::Mut) == (result_mode == proverb_core::Mode::Mut) {
                let core = self.declare(name_tok.index(), name_tok.text(self.text));
                return self.hold_reference_accessor(
                    inner,
                    core,
                    name_tok.text(self.text).to_owned(),
                );
            }
        }
        if !self.is_place(inner) {
            return Err(ny(
                inner.span(),
                "here",
                "an alias of an element, of a dereference or of a place an accessor yields",
            ));
        }
        if requested == Mode::Shr
            && !self.tys.names.deed_records.is_empty()
            && self.deed_record_type(inner).is_some()
            && let Some(source) = self.local_of(inner)
        {
            let core = self.declare(name_tok.index(), name_tok.text(self.text));
            let place = self.deed_record_place(inner)?;
            self.hold_source_place(name_tok, init, inner, place, core)?;
            let marker = self.charter_site(
                init,
                vec![],
                None,
                Some(RuntimeDeedSite::RecordAlias {
                    source,
                    destination: name_tok.index(),
                }),
            );
            self.emit(Stmt::Var(marker, CTy::Unit));
            return Ok(());
        }
        let place = self.place(inner)?;
        let core = self.declare(name_tok.index(), name_tok.text(self.text));
        self.hold_source_place(name_tok, init, inner, place, core)
    }

    fn bind_deed_field_alias(&mut self, statement: Node<'a>) -> R<bool> {
        if self.charter_sites.is_none() || statement.kind() != K::LetStmt {
            return Ok(false);
        }
        let Some(name_tok) = statement
            .child(K::IdentPat)
            .and_then(|pat| pat.child(K::Ident))
        else {
            return Ok(false);
        };
        let Some(init) = first_expr(statement)
            .filter(|init| init.kind() == K::RefExpr && init.child(K::Mut).is_none())
        else {
            return Ok(false);
        };
        if statement.child(K::PermBinds).is_some() {
            return Ok(false);
        }
        let Some(inner) = first_expr(init) else {
            return Ok(false);
        };
        let Some(place) = self.deed_field_alias_place(inner)? else {
            return Ok(false);
        };
        self.check_use(&place, Use::Read, inner.span())?;
        let binding = name_tok.index();
        let name = name_tok.text(self.text);
        let core = self.declare(binding, name);
        let marker = self.charter_site(
            inner,
            vec![],
            None,
            Some(RuntimeDeedSite::DeedFieldAlias(binding)),
        );
        self.emit(Stmt::Var(marker, CTy::Unit));
        // The logical field has no runtime place. Keep its source path
        // for overlap checks and close its ledger loan at alias cleanup.
        self.aliases.push(Alias {
            core,
            place,
            mode: Mode::Shr,
            depth: self.scopes.len(),
            name: name.to_owned(),
            shown: inner.text(self.text).to_owned(),
            at: init.span(),
            lifetime: None,
            borrowed_permission: None,
            deed_field: Some((binding, inner.index())),
            temporary: false,
            guard_binding: false,
        });
        Ok(true)
    }

    fn deed_field_alias_place(&self, expression: Node<'a>) -> R<Option<Place>> {
        if self.tys.names.deed_records.is_empty() {
            return Ok(None);
        }
        if expression.kind() == K::PathExpr
            && let Some(local) = self.local_of(expression)
            && let Some(name) = self.names.get(&local)
            && self
                .alias_of(name)
                .is_some_and(|alias| alias.deed_field.is_some())
        {
            return Ok(Some(Place::Loc(name.clone())));
        }
        if expression.kind() == K::FieldExpr
            && let Some(base) = first_expr(expression)
            && let Some(local) = self.local_of(base)
            && let Some(item) = self.deed_record_type(base)
            && let Some(label) = expression
                .children()
                .skip_while(|child| child.kind() != K::Dot)
                .find(|child| child.kind() == K::Ident)
            && let label = label.text(self.text)
            && self.checked.sigs.adts[&item]
                .fields
                .iter()
                .any(|field| field.name == label && charter::deed(self.checked, field.ty))
        {
            // Logical records have no runtime local. Use their source
            // binding identity for the alias overlap check and loan cleanup.
            let owner = if self.checked.sigs.adts[&item].logical {
                format!("$logical record {local}")
            } else {
                self.name_of(local, base.span())?
            };
            return Ok(Some(Place::Field(owner, label.to_owned())));
        }
        Ok(None)
    }

    fn hold_source_place(
        &mut self,
        name_tok: Node<'a>,
        init: Node<'a>,
        inner: Node<'a>,
        place: Place,
        core: String,
    ) -> R<()> {
        let mode = if init.child(K::Mut).is_some() {
            Mode::Mut
        } else {
            Mode::Shr
        };
        if let Some(parent) = self.aliases.iter_mut().find(|a| a.core == root(&place)) {
            parent.temporary = false;
        }
        self.prepare_place_hold(&place, mode, inner.span())?;
        self.emit_place_hold(
            core,
            place,
            mode,
            name_tok.text(self.text),
            inner,
            init.span(),
        );
        Ok(())
    }

    fn prepare_place_hold(&mut self, place: &Place, mode: Mode, at: Span) -> R<()> {
        let kind = if mode == Mode::Mut {
            Use::Change
        } else {
            Use::Read
        };
        self.check_use(place, kind, at)?;
        match place {
            // the hold borrows the place as a whole, as passing it would
            Place::Loc(x) => {
                let x = x.clone();
                self.whole(&x, at)?;
            }
            // The place is opened first, so that its other fields can be
            // used while the hold lasts: opening it then would use it as a
            // whole. One held by `&` is not opened, and nothing changes it.
            Place::Field(x, f) => {
                let x = x.clone();
                if let Some(from) = self.opened.get(&x).and_then(|m| m.get(f)) {
                    let shown = format!("{}.{f}", self.source_name(&x));
                    return Err(Box::new(crate::codes::used_moved(&shown, at, *from)));
                }
                let whole = Place::Loc(x.clone());
                let held = self.held_by_shared(&whole).is_some()
                    || self
                        .aliases
                        .iter()
                        .any(|a| matches!(&a.place, Place::Loc(y) if *y == x));
                if !held {
                    self.open_place(&x);
                }
            }
            Place::Elem(..) | Place::Range(..) => {}
            Place::Stat(_) if mode == Mode::Shr => {}
            Place::Stat(_) => {
                return Err(ny(at, "a literal is immutable", "a mutable alias of text"));
            }
        }
        Ok(())
    }

    fn emit_place_hold(
        &mut self,
        core: String,
        place: Place,
        mode: Mode,
        name: &str,
        origin: Node<'a>,
        at: Span,
    ) {
        let core_mode = match mode {
            Mode::Mut => proverb_core::Mode::Mut,
            _ => proverb_core::Mode::Shr,
        };
        self.emit(Stmt::Hold(core.clone(), core_mode, place.clone()));
        self.aliases.push(Alias {
            core,
            place,
            mode,
            depth: self.scopes.len(),
            name: name.to_owned(),
            shown: origin.text(self.text).to_owned(),
            at,
            lifetime: None,
            borrowed_permission: None,
            deed_field: None,
            temporary: false,
            guard_binding: false,
        });
    }

    fn projection_signature(f: &FnSig) -> bool {
        if f.ret_mode == Mode::Val || f.trait_owner.is_some() {
            return false;
        }
        let modes = f
            .receiver
            .map(|(mode, _)| mode)
            .into_iter()
            .chain(f.params.iter().map(|p| p.mode));
        if f.ret_mode == Mode::Mut {
            return modes.filter(|mode| *mode != Mode::Val).eq([Mode::Mut]);
        }
        modes.clone().all(|m| m != Mode::Mut) && modes.filter(|m| *m == Mode::Shr).count() == 1
    }

    fn projection_body(&mut self, expr: Node<'a>, at: Span) -> R<Stmt> {
        let unsupported = || {
            ny(
                at,
                "returned by a mode",
                "an accessor, a function that returns by `&` or `&mut`",
            )
        };
        match expr.kind() {
            K::Block => {
                let mut statements = expr.children().filter(|n| !n.is_token()).peekable();
                let mut stmt = statements.next().ok_or_else(unsupported)?;
                let has_prefix = statements.peek().is_some();
                if has_prefix {
                    self.open();
                }
                while statements.peek().is_some() {
                    if self.checked.sigs.fns[self.current.0 as usize].ret_mode != Mode::Mut
                        || !self.statement(stmt)?
                    {
                        return Err(unsupported());
                    }
                    stmt = statements.next().expect("peeked statement");
                }
                if stmt.kind() != K::ExprStmt {
                    return Err(unsupported());
                }
                let value = first_expr(stmt).ok_or_else(unsupported)?;
                if stmt.child(K::Semi).is_some() && value.kind() != K::ReturnExpr {
                    return Err(unsupported());
                }
                let tail = self.projection_body(value, at)?;
                if has_prefix {
                    self.emit(tail);
                    Ok(self.close(true))
                } else {
                    Ok(tail)
                }
            }
            K::RefExpr | K::ParenExpr | K::ReturnExpr => {
                self.projection_body(first_expr(expr).ok_or_else(unsupported)?, at)
            }
            K::MatchExpr => self.payload_projection(expr),
            K::IfExpr => {
                let (test, yes, Some(no)) = expr.conditional_parts().ok_or_else(unsupported)?
                else {
                    return Err(unsupported());
                };
                if !matches!(test.kind(), K::PathExpr | K::Lit) {
                    return Err(unsupported());
                }
                Ok(Stmt::Ite(
                    self.operand(test)?,
                    Box::new(self.projection_body(yes, at)?),
                    Box::new(self.projection_body(no, at)?),
                ))
            }
            K::IndexExpr => {
                let parts = exprs(expr);
                let [base, index] = parts.as_slice() else {
                    return Err(unsupported());
                };
                if base.kind() != K::PathExpr
                    || !matches!(
                        self.tys.kind(self.ty_of(*base)?),
                        Kind::Array(..) | Kind::Slice(_)
                    )
                    || !matches!(index.kind(), K::PathExpr | K::Lit)
                {
                    return Err(unsupported());
                }
                let Place::Loc(parent) = self.place(*base)? else {
                    return Err(unsupported());
                };
                if !self.shared.contains(&parent)
                    || !matches!(
                        self.core_ty(self.ty_of(*index)?, index.span())?,
                        CTy::TargetInt(_, false)
                    )
                {
                    return Err(unsupported());
                }
                // Returning ends the frame. The address captures this index
                // immediately, before the caller can change it.
                let ix = match self.operand(*index)? {
                    Operand::Copy(Place::Loc(name)) => Ix::Loc(name),
                    Operand::TargetInteger(_, false, value) => {
                        Ix::Lit(value.parse().map_err(|_| unsupported())?)
                    }
                    _ => return Err(unsupported()),
                };
                Ok(Stmt::ReturnPlace(
                    Place::Elem(Root::Loc(parent), ix),
                    vec![],
                ))
            }
            K::PathExpr | K::FieldExpr => {
                if expr.kind() == K::FieldExpr
                    && !first_expr(expr).is_some_and(|e| e.kind() == K::PathExpr)
                {
                    return Err(unsupported());
                }
                let place = self.place(expr)?;
                if !matches!(&place, Place::Loc(x) | Place::Field(x, _) if self.shared.contains(x))
                {
                    return Err(unsupported());
                }
                Ok(Stmt::ReturnPlace(place, vec![]))
            }
            _ => Err(unsupported()),
        }
    }

    fn ordinary_projection(&self, e: Node<'_>) -> Option<Mode> {
        self.body.calls.get(&e.index()).and_then(|call| {
            let signature = &self.checked.sigs.fns[call.function.0 as usize];
            (Self::projection_signature(signature)
                && self
                    .resolved
                    .world
                    .file(signature.file)
                    .parsed
                    .tree
                    .node(signature.node)
                    .child(K::Block)
                    .is_some()
                && !self
                    .tys
                    .names
                    .lifetime_bindings
                    .contains_key(&call.function))
            .then_some(signature.ret_mode)
        })
    }

    fn hold_projection(&mut self, expression: Node<'a>, core: String, name: String) -> R<()> {
        let called = if expression.kind() == K::MethodCall {
            self.method_call(expression)?
        } else {
            self.call(expression)?
        };
        let args = match &called {
            RVal::Call(_, args, _, _) | RVal::Instance(_, args, _, _) => args,
            _ => return Err(ny(expression.span(), "here", "this accessor call")),
        };
        let (place, mode) = args
            .iter()
            .find_map(|arg| match arg {
                Arg::Shr(p) => Some((p.clone(), Mode::Shr)),
                Arg::Mut(p) => Some((p.clone(), Mode::Mut)),
                _ => None,
            })
            .ok_or_else(|| {
                ny(
                    expression.span(),
                    "here",
                    "a projection without its borrowed parent",
                )
            })?;
        self.attach_call_proofs(expression, &called)?;
        self.emit(match called {
            RVal::Call(target, args, perms, gives) => {
                Stmt::HoldCall(core.clone(), target, args, perms, gives)
            }
            RVal::Instance(target, args, perms, gives) => {
                Stmt::HoldCallInstance(core.clone(), target, args, perms, gives)
            }
            _ => unreachable!(),
        });
        self.aliases.push(Alias {
            core,
            place,
            mode,
            depth: self.scopes.len(),
            name,
            shown: expression.text(self.text).to_owned(),
            at: expression.span(),
            lifetime: None,
            borrowed_permission: None,
            deed_field: None,
            temporary: false,
            guard_binding: false,
        });
        Ok(())
    }

    fn reference_accessor(
        &self,
        expression: Node<'a>,
    ) -> Option<(&proverb_types::BodyCall, proverb_core::Mode)> {
        if expression.kind() != K::MethodCall {
            return None;
        }
        let call = self.body.calls.get(&expression.index())?;
        Some((
            call,
            self.tys
                .names
                .lifetime_bindings
                .get(&call.function)?
                .lifetime_accessor()?,
        ))
    }

    fn hold_reference_accessor(
        &mut self,
        expression: Node<'a>,
        core: String,
        name: String,
    ) -> R<()> {
        let (call, mode) = self
            .reference_accessor(expression)
            .ok_or_else(|| ny(expression.span(), "here", "this reference accessor"))?;
        let receiver =
            first_expr(expression).ok_or_else(|| ny(expression.span(), "here", "this accessor"))?;
        let target = self.call_target(call, expression.span())?;
        let (borrowed, outputs) =
            self.call_permissions(call.function, expression, None, None, None, None)?;
        if !outputs.is_empty() {
            return Err(ny(
                expression.span(),
                "this accessor",
                "an accessor returning permissions",
            ));
        }
        let (arg, place, mode) = if mode == proverb_core::Mode::Mut {
            let arg = self.arg(receiver, Mode::Mut)?;
            let Arg::Mut(place) = &arg else {
                unreachable!()
            };
            let place = place.clone();
            (arg, place, Mode::Mut)
        } else {
            (
                Arg::Val(self.operand(receiver)?),
                Place::Loc(self.fresh_name()),
                Mode::Shr,
            )
        };
        let borrowed_permission = match borrowed.as_slice() {
            [proverb_core::LArg::Shr(name)] if self.tracks_permissions => Some(name.clone()),
            _ => None,
        };
        self.emit(Stmt::HoldCallInstance(
            core.clone(),
            target,
            vec![arg],
            borrowed,
            vec![],
        ));
        self.aliases.push(Alias {
            core,
            place,
            mode,
            depth: self.scopes.len(),
            name,
            shown: expression.text(self.text).to_owned(),
            at: expression.span(),
            lifetime: None,
            borrowed_permission,
            deed_field: None,
            temporary: false,
            guard_binding: false,
        });
        Ok(())
    }

    fn local_mentions(&self, local: &str, key: &str) -> bool {
        self.indexed_locals.get(local).is_some_and(|ty| {
            let substitution = proverb_core::generics::substitute::Substitution {
                indices: [(key.to_owned(), Term::Const(key.to_owned()))].into(),
                ..Default::default()
            };
            substitution.ty(ty) != *ty
        })
    }

    fn lending_scope(&mut self, statement: Node<'a>, place: Node<'a>, mode: Mode) -> R<()> {
        let binding = if mode == Mode::Mut {
            self.tys.names.mutable_scope
        } else {
            self.tys.names.shared_scope
        };
        let Some((enter, exit)) = binding else {
            return Err(ny(
                statement.span(),
                "here",
                "a missing standard lifetime binding",
            ));
        };
        let pattern = statement
            .children()
            .find(|n| matches!(n.kind(), K::IdentPat | K::TuplePat));
        let name = pattern
            .and_then(|p| {
                if p.kind() == K::TuplePat {
                    p.children()
                        .filter(|n| n.kind() == K::IdentPat)
                        .nth(1)
                        .and_then(|n| n.child(K::Ident))
                } else {
                    p.child(K::Ident)
                }
            })
            .ok_or_else(|| ny(statement.span(), "here", "this lending pattern"))?;
        let pointee = self.core_ty(self.ty_of(place)?, place.span())?;
        let mut held = self.place(place)?;
        self.check_use(
            &held,
            if mode == Mode::Mut {
                Use::Change
            } else {
                Use::Read
            },
            place.span(),
        )?;
        if let Place::Loc(local) = &held {
            self.whole(local, place.span())?;
        }
        let reference = self.declare(name.index(), name.text(self.text));
        if mode == Mode::Mut {
            let parent = self.fresh_name();
            self.emit(Stmt::Hold(
                parent.clone(),
                proverb_core::Mode::Mut,
                held.clone(),
            ));
            self.aliases.push(Alias {
                core: parent.clone(),
                place: held,
                mode,
                depth: self.scopes.len(),
                name: name.text(self.text).to_owned(),
                shown: place.text(self.text).to_owned(),
                at: statement.span(),
                lifetime: None,
                borrowed_permission: None,
                deed_field: None,
                temporary: false,
                guard_binding: false,
            });
            held = Place::Loc(parent);
        }
        let hold = self.fresh_name();
        let token = self.fresh_name();
        let key = crate::permissions::scope_key(statement.index());
        let enter = proverb_core::CallTarget::Function(
            self.tys.names.fns[&enter].clone(),
            vec![pointee.clone()],
            vec![],
        );
        let exit = proverb_core::CallTarget::Function(
            self.tys.names.fns[&exit].clone(),
            vec![pointee],
            vec![Term::Var(key.clone())],
        );
        self.emit(Stmt::Hold(
            hold.clone(),
            proverb_core::Mode::Shr,
            held.clone(),
        ));
        self.emit(Stmt::EnterInstance(
            reference.clone(),
            enter,
            exit.clone(),
            hold.clone(),
            vec![key.clone(), token.clone()],
        ));
        self.aliases.push(Alias {
            core: hold,
            place: held,
            mode: Mode::Shr,
            depth: self.scopes.len(),
            name: name.text(self.text).to_owned(),
            shown: place.text(self.text).to_owned(),
            at: statement.span(),
            lifetime: Some(LifetimeScope {
                key,
                token,
                reference,
                exit,
            }),
            borrowed_permission: None,
            deed_field: None,
            temporary: false,
            guard_binding: false,
        });
        Ok(())
    }

    fn scoped_expression(&mut self, expression: Node<'a>) -> R<Node<'a>> {
        let lend = self
            .body
            .lends
            .get(&expression.index())
            .ok_or_else(|| ny(expression.span(), "here", "this using expression"))?;
        let block = expression
            .child(K::Block)
            .ok_or_else(|| ny(expression.span(), "here", "a using expression with no body"))?;
        self.lending_scope(
            expression,
            self.resolved
                .world
                .file(self.file)
                .parsed
                .tree
                .node(lend.place),
            lend.mode,
        )?;
        Ok(block)
    }

    /// Release the aliases bound in the scopes from `depth` in, newest
    /// first, where control leaves them: at the end of their block
    /// (`end`), or by a jump or a return. The place of a `&mut` alias is
    /// whole there (`values.alias.whole`). The aliases stay in force for
    /// what is written after a jump; the block's end drops them.
    fn release(&mut self, depth: usize, at: Span, end: bool) -> R<()> {
        for i in (0..self.aliases.len()).rev() {
            if self.aliases[i].depth < depth {
                continue;
            }
            self.release_alias(i, at, end)?;
        }
        // what an alias released held a field of may close now
        self.settle_within(depth);
        Ok(())
    }

    fn release_alias(&mut self, i: usize, at: Span, end: bool) -> R<()> {
        let a = self.aliases[i].clone();
        // every alias made through this one is released by now
        if let Some((binding, origin)) = a.deed_field {
            let marker = self.charter_site_at(
                origin,
                vec![],
                None,
                Some(RuntimeDeedSite::ReleaseDeedFieldAlias(binding)),
            );
            self.emit(Stmt::Var(marker, CTy::Unit));
            return Ok(());
        }
        if let Some(moved) = self.opened.get(&a.core) {
            if let Some((f, from)) = moved.iter().next() {
                let what = if f == WHOLE {
                    a.name.clone()
                } else {
                    format!("{}.{f}", a.name)
                };
                if a.mode == Mode::Mut {
                    return Err(Box::new(crate::codes::alias_not_whole(
                        &a.name, &a.shown, &what, *from, at, end, a.at,
                    )));
                }
            } else {
                self.emit(Stmt::Pack(a.core.clone()));
            }
            self.opened.remove(&a.core);
        }
        if let Some(scope) = &a.lifetime {
            let locals: Vec<_> = self.scopes[a.depth - 1..]
                .iter()
                .rev()
                .flatten()
                .filter(|name| self.local_mentions(name, &scope.key))
                .cloned()
                .collect();
            for local in locals {
                self.emit(Stmt::End(local.clone()));
                if end {
                    self.ended_locals.insert(local);
                }
            }
            self.emit(Stmt::End(scope.reference.clone()));
            let result = self.fresh_name();
            self.emit(Stmt::Var(result.clone(), CTy::Unit));
            self.emit(Stmt::Assign(
                Place::Loc(result.clone()),
                RVal::Instance(
                    scope.exit.clone(),
                    vec![Arg::Shr(Place::Loc(a.core.clone()))],
                    vec![proverb_core::LArg::Own(scope.token.clone())],
                    vec![],
                ),
            ));
            self.emit(Stmt::End(result));
        }
        self.emit(Stmt::Release(a.core.clone()));
        Ok(())
    }

    /// An operand that does not name an alias of the scopes from `depth`
    /// in, which are about to be released: one that does is copied or moved
    /// into a temporary first.
    fn unalias(&mut self, v: Operand, ty: Ty, depth: usize, at: Span) -> R<Operand> {
        let named = match &v {
            Operand::Copy(p) | Operand::Move(p) => self
                .aliases
                .iter()
                .any(|a| a.depth >= depth && a.core == root(p)),
            _ => false,
        };
        if !named {
            return Ok(v);
        }
        let core = self.core_ty(ty, at)?;
        let t = self.temp(core);
        self.emit(Stmt::Assign(Place::Loc(t.clone()), RVal::Use(v)));
        Ok(Operand::Move(Place::Loc(t)))
    }

    /// A return of `v`: the aliases released, then what is held by `&mut`
    /// whole.
    fn ret(&mut self, v: Operand, ty: Ty, at: Span) -> R<()> {
        let v = if self.aliases.is_empty() {
            v
        } else {
            let v = self.unalias(v, ty, 0, at)?;
            self.release(0, at, false)?;
            v
        };
        self.returning(at)?;
        if self.proof_root.is_some() {
            self.proof_event(ProofEvent::Return, at)?;
        }
        self.emit_return(v, at)?;
        Ok(())
    }

    /// The operand for a use of a place by value: a copy, or a move. A move
    /// out of a field opens the place (`values.open.move`); a move of a
    /// whole alias leaves it moved-out until it is given a value again.
    fn place_operand(&mut self, p: Place, ty: Ty, at: Span) -> R<Operand> {
        if matches!(self.tys.kind(ty), Kind::Adt(item, _) if self.tys.names.deed_records.contains(&item))
        {
            return Err(ny(
                at,
                "this struct",
                "moving or copying a whole token record",
            ));
        }
        if matches!(self.tys.kind(ty), Kind::Std(proverb_types::Std::Alive, _)) {
            return Err(ny(
                at,
                "this permission",
                "a permission used as a runtime value",
            ));
        }
        let copy = self.tys.copy(ty);
        if !copy && matches!(p, Place::Elem(..) | Place::Range(..)) {
            return Err(ny(
                at,
                "borrow the indexed place instead",
                "moving an array or slice element",
            ));
        }
        let kind = if copy { Use::Read } else { Use::Change };
        self.check_use(&p, kind, at)?;
        if !copy && let Some((held, bound)) = self.held_by_shared(&p) {
            let shown = &self.text[at.start as usize..at.end as usize];
            return Err(Box::new(crate::codes::moved_from_shared(
                shown, &held, at, bound,
            )));
        }
        // a whole alias moved out holds nothing to read until it is given
        // a value again
        if let Some(from) = self.opened.get(root(&p)).and_then(|m| m.get(WHOLE)) {
            let x = self.source_name(root(&p));
            return Err(Box::new(crate::codes::used_moved(&x, at, *from)));
        }
        match &p {
            Place::Loc(x) if !copy && (self.alias_of(x).is_some() || self.borrowed.contains(x)) => {
                self.whole(x, at)?;
                self.opened.insert(
                    x.clone(),
                    std::iter::once((WHOLE.to_string(), at)).collect(),
                );
            }
            Place::Loc(x) => self.whole(x, at)?,
            Place::Field(x, f) if !copy => {
                self.open_place(x);
                if let Some(moved) = self.opened.get_mut(x) {
                    moved.insert(f.clone(), at);
                }
            }
            _ => {}
        }
        Ok(if copy {
            Operand::Copy(p)
        } else {
            Operand::Move(p)
        })
    }

    fn name_of(&self, decl: u32, at: Span) -> R<String> {
        self.names
            .get(&decl)
            .cloned()
            .ok_or_else(|| ny(at, "here", "a name bound where the core cannot bind it yet"))
    }

    // ---- places and operands -----------------------------------------------

    fn text_place(&mut self, token: Node<'_>) -> R<Place> {
        let index = token.index();
        if let Some(literal) = self.text_literals.get(&index) {
            return Ok(Place::Stat(literal.name.clone()));
        }
        let text = proverb_syntax::lex::string_value(token.text(self.text))
            .ok_or_else(|| ny(token.span(), "here", "this text literal"))?;
        let name = format!("#text:{}:{index}", self.file.0);
        self.text_literals.insert(
            index,
            proverb_core::StaticDecl {
                name: name.clone(),
                ty: CTy::Str,
                init: Term::Bytes(text),
                is_mut: false,
            },
        );
        Ok(Place::Stat(name))
    }

    /// A place: a local, a field, an indexed place or an immutable literal.
    fn place(&mut self, e: Node<'a>) -> R<Place> {
        match e.kind() {
            K::ParenExpr => match first_expr(e) {
                Some(i) => self.place(i),
                None => Err(ny(e.span(), "here", "this place")),
            },
            K::PathExpr => match self.local_of(e) {
                Some(decl) => {
                    if !self.tys.names.deed_records.is_empty() && self.deed_record_type(e).is_some()
                    {
                        return Err(ny(
                            e.span(),
                            "this struct",
                            "using a deed record as a whole place",
                        ));
                    }
                    let x = self.name_of(decl, e.span())?;
                    match self.deferred.get(&decl) {
                        Some(Given::No) => {
                            return Err(Box::new(crate::codes::not_assigned(&x, e.span(), None)));
                        }
                        Some(Given::Some(s)) => {
                            return Err(Box::new(crate::codes::not_assigned(
                                &x,
                                e.span(),
                                Some(*s),
                            )));
                        }
                        _ => {}
                    }
                    Ok(Place::Loc(x))
                }
                None => Err(ny(
                    e.span(),
                    "not a local",
                    "a place that is not a local or a field of one",
                )),
            },
            K::Lit if e.child(K::Str).is_some() => self.text_place(e.child(K::Str).unwrap()),
            K::CallExpr | K::MethodCall if self.ordinary_projection(e).is_some() => {
                let temporary = self.fresh_name();
                self.hold_projection(e, temporary.clone(), e.text(self.text).to_owned())?;
                self.aliases
                    .last_mut()
                    .expect("just bound the accessor")
                    .temporary = true;
                Ok(Place::Loc(temporary))
            }
            K::MethodCall if self.reference_accessor(e).is_some() => {
                let temporary = self.fresh_name();
                self.hold_reference_accessor(e, temporary.clone(), e.text(self.text).to_owned())?;
                let hold = self.aliases.last_mut().expect("just bound the accessor");
                hold.temporary = hold.mode == Mode::Mut;
                Ok(Place::Loc(temporary))
            }
            K::IndexExpr => self.index_place(e),
            K::FieldExpr => {
                let base = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this field"))?;
                let field = e
                    .children()
                    .skip_while(|c| c.kind() != K::Dot)
                    .find(|c| c.kind() == K::Ident)
                    .ok_or_else(|| ny(e.span(), "here", "a field of a tuple"))?;
                let root = self.projection_root(base, || {
                    ny(e.span(), "a field of a field", "a field of a field")
                })?;
                Ok(Place::Field(root, field.text(self.text).to_owned()))
            }
            _ => Err(ny(
                e.span(),
                "not a place",
                "a borrow of a value that is not a place",
            )),
        }
    }

    /// Core field and element projections start at a local. Reborrow an
    /// intermediate part of an already shared place at its original address.
    fn projection_root(
        &mut self,
        base: Node<'a>,
        unsupported: impl FnOnce() -> Box<Diagnostic>,
    ) -> R<String> {
        if !self.tys.names.deed_records.is_empty()
            && self.deed_record_type(base).is_some()
            && let Some(local) = self.local_of(base)
        {
            let name = self.name_of(local, base.span())?;
            if self
                .alias_of(&name)
                .is_some_and(|alias| alias.mode == Mode::Shr)
                || self.checked.sigs.fns[self.current.0 as usize]
                    .params
                    .iter()
                    .any(|p| p.decl == local && p.mode == Mode::Shr)
            {
                return Ok(name);
            }
        }
        let place = self.place(base)?;
        match place {
            Place::Loc(root) => Ok(root),
            Place::Field(..) | Place::Elem(..) if self.held_by_shared(&place).is_some() => {
                self.check_use(&place, Use::Read, base.span())?;
                let alias = self.fresh_name();
                self.emit_place_hold(
                    alias.clone(),
                    place,
                    Mode::Shr,
                    base.text(self.text),
                    base,
                    base.span(),
                );
                Ok(alias)
            }
            _ => Err(unsupported()),
        }
    }

    /// Save the evaluated index before another call argument can change it.
    fn index_value(&mut self, e: Node<'a>) -> R<Ix> {
        let core = self.core_ty(self.ty_of(e)?, e.span())?;
        if !matches!(core, CTy::TargetInt(_, false)) {
            return Err(ny(e.span(), "an index requires `usize`", "this index"));
        }
        let value = self.operand(e)?;
        if let Operand::TargetInteger(_, false, ref n) = value
            && let Ok(n) = n.parse()
        {
            return Ok(Ix::Lit(n));
        }
        let name = self.temp(core);
        self.emit(Stmt::Assign(Place::Loc(name.clone()), RVal::Use(value)));
        Ok(Ix::Loc(name))
    }

    fn index_place(&mut self, e: Node<'a>) -> R<Place> {
        let parts = exprs(e);
        let [base, index] = parts.as_slice() else {
            return Err(ny(e.span(), "here", "this index"));
        };
        if !matches!(
            self.tys.kind(self.ty_of(*base)?),
            Kind::Array(..) | Kind::Slice(_)
        ) {
            return Err(ny(base.span(), "here", "indexing through an accessor"));
        }
        let name = self.projection_root(*base, || {
            ny(base.span(), "here", "indexing a place other than a local")
        })?;
        if index.kind() != K::RangeExpr {
            return Ok(Place::Elem(Root::Loc(name), self.index_value(*index)?));
        }
        let dots = index.child(K::DotDot).ok_or_else(|| {
            ny(
                index.span(),
                "use a half-open range",
                "an inclusive slice range",
            )
        })?;
        let ends = exprs(*index);
        let lo = match ends.iter().find(|end| end.span().end <= dots.span().start) {
            Some(lo) => self.index_value(*lo)?,
            None => Ix::Lit(0),
        };
        let hi = match ends.iter().find(|end| end.span().start >= dots.span().end) {
            Some(hi) => self.index_value(*hi)?,
            None => {
                let bits = IntTy::Usize.bits(self.checked.sigs.target);
                let saved = self.temp(CTy::TargetInt(bits, false));
                self.emit(Stmt::Assign(
                    Place::Loc(saved.clone()),
                    RVal::Len(Place::Loc(name.clone())),
                ));
                Ix::Loc(saved)
            }
        };
        Ok(Place::Range(Root::Loc(name), lo, hi))
    }

    /// Whether an expression names a place, without writing anything.
    fn is_place(&self, e: Node<'_>) -> bool {
        match e.kind() {
            K::ParenExpr => first_expr(e).is_some_and(|i| self.is_place(i)),
            K::PathExpr => self.local_of(e).is_some(),
            K::CallExpr | K::MethodCall => {
                self.reference_accessor(e).is_some() || self.ordinary_projection(e).is_some()
            }
            K::FieldExpr | K::IndexExpr => first_expr(e).is_some_and(|b| self.is_place(b)),
            K::Lit => e.child(K::Str).is_some_and(|t| {
                let text = t.text(self.text);
                text.starts_with('"') || text.starts_with("r\"")
            }),
            _ => false,
        }
    }

    /// The value of an expression, as an operand.
    fn operand(&mut self, e: Node<'a>) -> R<Operand> {
        if e.kind() == K::PrefixExpr
            && e.child(K::Minus).is_some()
            && !matches!(self.tys.kind(self.ty_of(e)?), Kind::Float(_))
        {
            let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this negation"))?;
            if inner.kind() != K::Lit {
                let core = self.core_ty(self.ty_of(e)?, e.span())?;
                let dst = self.temp(core);
                let value = self.rval(e)?;
                self.emit(Stmt::Assign(Place::Loc(dst.clone()), value));
                return Ok(Operand::Move(Place::Loc(dst)));
            }
            let Kind::Int(t) = self.tys.kind(self.ty_of(e)?) else {
                return Err(ny(e.span(), "here", "this negation"));
            };
            let tok = inner
                .child(K::Int)
                .ok_or_else(|| ny(e.span(), "here", "this negation"))?;
            let text: String = tok.text(self.text).chars().filter(|c| *c != '_').collect();
            let digits = text.trim_end_matches(t.name());
            let (radix, digits) = if let Some(d) = digits.strip_prefix("0x") {
                (16, d)
            } else if let Some(d) = digits.strip_prefix("0o") {
                (8, d)
            } else if let Some(d) = digits.strip_prefix("0b") {
                (2, d)
            } else {
                (10, digits)
            };
            let n = u128::from_str_radix(digits, radix)
                .map_err(|_| ny(e.span(), "here", "this integer literal"))?;
            let constructor = if matches!(t, IntTy::Usize | IntTy::Isize) {
                Operand::TargetInteger
            } else {
                Operand::Integer
            };
            return Ok(constructor(
                t.bits(self.checked.sigs.target),
                t.signed(),
                if n == 0 { "0".into() } else { format!("-{n}") },
            ));
        }
        if e.kind() == K::Lit && !matches!(self.tys.kind(self.ty_of(e)?), Kind::Float(_)) {
            return self.literal(e);
        }
        if e.kind() == K::TupleExpr && first_expr(e).is_none() {
            return Ok(Operand::Unit);
        }
        if self.is_place(e) {
            let ty = self.ty_of(e)?;
            let p = self.place(e)?;
            return self.place_operand(p, ty, e.span());
        }
        let ty = self.ty_of(e)?;
        if matches!(self.tys.kind(ty), Kind::Never) {
            self.effect(e)?;
            return Ok(Operand::Unit);
        }
        let core = self.core_ty(ty, e.span())?;
        if matches!(core, CTy::Unit) {
            self.effect(e)?;
            return Ok(Operand::Unit);
        }
        let t = self.temp(core);
        self.compute_into(e, Place::Loc(t.clone()))?;
        Ok(Operand::Move(Place::Loc(t)))
    }

    fn literal(&mut self, e: Node<'_>) -> R<Operand> {
        let Some(tok) = e.children().next() else {
            return Err(ny(e.span(), "here", "this literal"));
        };
        match tok.kind() {
            K::True => Ok(Operand::Bool(true)),
            K::False => Ok(Operand::Bool(false)),
            K::Char => {
                let text = tok.text(self.text);
                let scalar = proverb_syntax::lex::character_value(text).ok_or_else(|| {
                    ny(tok.span(), "expected a character", "this character literal")
                })?;
                if text.starts_with('b') {
                    Ok(Operand::Integer(8, false, scalar.to_string()))
                } else {
                    Ok(Operand::Char(scalar))
                }
            }
            K::Int => {
                let Kind::Int(t) = self.tys.kind(self.ty_of(e)?) else {
                    return Err(ny(e.span(), "here", "this integer type"));
                };
                self.integer_literal_operand(tok, t, false)
            }
            _ => Err(ny(
                e.span(),
                "here",
                "a literal other than an integer or a `bool`",
            )),
        }
    }

    /// Compute an expression into a moved-out place.
    fn compute_into(&mut self, e: Node<'a>, dst: Place) -> R<()> {
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.compute_into(exprs(e)[0], dst),
            K::IfExpr => self.if_expr(e, Some(dst)),
            K::MatchExpr => self.match_expr(e, Some(dst)),
            K::Block | K::UsingExpr => {
                self.open();
                let block = if e.kind() == K::UsingExpr {
                    self.scoped_expression(e)?
                } else {
                    e
                };
                let ended = self.block_into(block, dst)?;
                let b = self.close(ended);
                self.emit(b);
                Ok(())
            }
            _ => {
                let r = self.rval(e)?;
                self.emit_assignment(e, dst, r)?;
                Ok(())
            }
        }
    }

    /// A right-hand side: what can be assigned to a place in one statement.
    fn rval(&mut self, e: Node<'a>) -> R<RVal> {
        match e.kind() {
            K::ArrayExpr => self.array(e),
            K::RepeatExpr => self.repeat(e),
            K::BinExpr => self.binary(e),
            K::PrefixExpr if e.child(K::Bang).is_some() => {
                let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this negation"))?;
                let ty = self.ty_of(inner)?;
                let c = self.operand(inner)?;
                match self.tys.kind(ty) {
                    Kind::Bool => Ok(RVal::Use(self.not(c, e.span())?)),
                    Kind::Int(t) => {
                        let all_bits = if t.signed() {
                            "-1".into()
                        } else {
                            t.max(self.checked.sigs.target).to_string()
                        };
                        Ok(RVal::Prim(
                            self.primitive_name("bxor", ty),
                            c,
                            self.integer_operand(t, all_bits),
                        ))
                    }
                    _ => Err(ny(e.span(), "here", "bitwise negation of a non-integer")),
                }
            }
            K::CallExpr | K::MethodCall if self.ordinary_projection(e).is_some() => {
                Ok(RVal::Use(self.operand(e)?))
            }
            K::CallExpr => self.call(e),
            K::WithPerms => self.contract_call(e, None, None),
            K::CastExpr => {
                let value = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this conversion"))?;
                if self.tys.kind(self.ty_of(value)?) != Kind::Char
                    || self.tys.kind(self.ty_of(e)?) != Kind::Int(IntTy::U32)
                {
                    return Err(ny(e.span(), "here", "this conversion"));
                }
                Ok(RVal::Unary(
                    proverb_core::UnaryOp::CharCode,
                    self.operand(value)?,
                ))
            }
            K::MethodCall if self.reference_accessor(e).is_some() => {
                Ok(RVal::Use(self.operand(e)?))
            }
            K::MethodCall => self.method_call(e),
            K::StructExpr => self.struct_expr(e),
            K::PathExpr if !self.is_place(e) => self.unit_variant(e),
            K::Lit if matches!(self.tys.kind(self.ty_of(e)?), Kind::Float(_)) => {
                self.float_literal(e, false)
            }
            K::Lit => Ok(RVal::Use(self.operand(e)?)),
            K::TupleExpr if first_expr(e).is_none() => Ok(RVal::Use(Operand::Unit)),
            K::PrefixExpr if e.child(K::Minus).is_some() => {
                let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this negation"))?;
                if inner.kind() == K::Lit {
                    if matches!(self.tys.kind(self.ty_of(e)?), Kind::Float(_)) {
                        return self.float_literal(inner, true);
                    }
                    return Ok(RVal::Use(self.operand(e)?));
                }
                let ty = self.ty_of(e)?;
                let Kind::Int(t) = self.tys.kind(ty) else {
                    return Err(ny(e.span(), "here", "this negation"));
                };
                let rhs = self.operand(inner)?;
                Ok(RVal::Prim(
                    self.primitive_name("sub", ty),
                    self.integer_operand(t, "0".into()),
                    rhs,
                ))
            }
            _ if self.is_place(e) => Ok(RVal::Use(self.operand(e)?)),
            _ => Err(ny(e.span(), "here", "this expression")),
        }
    }

    fn array(&mut self, e: Node<'a>) -> R<RVal> {
        let elements = exprs(e);
        if elements.is_empty() {
            let CTy::Array(elem, _) = self.core_ty(self.ty_of(e)?, e.span())? else {
                return Err(ny(e.span(), "here", "this array literal"));
            };
            return Ok(RVal::EmptyArray(*elem));
        }
        let mut values = Vec::with_capacity(elements.len());
        for (i, elem) in elements.iter().enumerate() {
            let value = self.operand(*elem)?;
            let value =
                if i + 1 < elements.len() && matches!(value, Operand::Copy(_) | Operand::Move(_)) {
                    let core = self.core_ty(self.ty_of(*elem)?, elem.span())?;
                    let saved = self.temp(core);
                    self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(value)));
                    Operand::Move(Place::Loc(saved))
                } else {
                    value
                };
            values.push(value);
        }
        Ok(RVal::Array(values))
    }

    fn repeat(&mut self, e: Node<'a>) -> R<RVal> {
        let Some((elem, n)) = (match self.tys.kind(self.ty_of(e)?) {
            Kind::Array(elem, Some(n)) => match self.tys.kind(n) {
                Kind::ConstLen(n) => Some((elem, n)),
                _ => None,
            },
            _ => None,
        }) else {
            return Err(ny(
                e.span(),
                "here",
                "an array repetition without a literal length",
            ));
        };
        let value = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this array repetition"))?;
        if n == 0 {
            return Err(ny(
                e.span(),
                "use `[]` for an empty array",
                "a zero-count array repeat",
            ));
        }
        if n > 1 && !self.tys.copy(elem) {
            return Err(ny(
                value.span(),
                "the element must be Copy",
                "repeating a non-Copy element",
            ));
        }
        Ok(RVal::ArrayRepeat(self.operand(value)?, n))
    }

    fn float_literal(&self, e: Node<'_>, negative: bool) -> R<RVal> {
        let Kind::Float(width) = self.tys.kind(self.ty_of(e)?) else {
            return Err(ny(e.span(), "here", "this float literal"));
        };
        let tok = e
            .child(K::Float)
            .ok_or_else(|| ny(e.span(), "here", "this float literal"))?;
        let text = tok
            .text(self.text)
            .trim_end_matches(if width == 32 { "f32" } else { "f64" })
            .replace('_', "");
        let text = if negative { format!("-{text}") } else { text };
        let raw = match width {
            32 => text.parse::<f32>().map(|n| u64::from(n.to_bits())),
            64 => text.parse::<f64>().map(f64::to_bits),
            _ => return Err(ny(e.span(), "here", "this float width")),
        }
        .map_err(|_| ny(e.span(), "here", "this float literal"))?;
        let operand = self.integer_operand(
            if width == 32 { IntTy::U32 } else { IntTy::U64 },
            raw.to_string(),
        );
        Ok(RVal::Unary(proverb_core::UnaryOp::FloatFromBits, operand))
    }

    fn integer_literal_operand(&self, tok: Node<'_>, t: IntTy, negative: bool) -> R<Operand> {
        let text: String = tok.text(self.text).chars().filter(|c| *c != '_').collect();
        let digits = text.trim_end_matches(t.name());
        let (radix, digits) = if let Some(d) = digits.strip_prefix("0x") {
            (16, d)
        } else if let Some(d) = digits.strip_prefix("0o") {
            (8, d)
        } else if let Some(d) = digits.strip_prefix("0b") {
            (2, d)
        } else {
            (10, digits)
        };
        let n = u128::from_str_radix(digits, radix)
            .map_err(|_| ny(tok.span(), "here", "this integer literal"))?;

        if t == IntTy::U32 {
            let value =
                u32::try_from(n).map_err(|_| ny(tok.span(), "out of range", "this u32 literal"))?;
            if negative {
                return Err(ny(
                    tok.span(),
                    "unsigned type",
                    "this negative integer literal",
                ));
            }
            return Ok(Operand::Nat(u64::from(value)));
        }
        let value = if negative && n != 0 {
            format!("-{n}")
        } else {
            n.to_string()
        };
        Ok(self.integer_operand(t, value))
    }

    fn integer_operand(&self, ty: IntTy, value: String) -> Operand {
        if ty == IntTy::U32 {
            return Operand::Nat(value.parse().expect("validated u32 operand"));
        }
        let make = if matches!(ty, IntTy::Usize | IntTy::Isize) {
            Operand::TargetInteger
        } else {
            Operand::Integer
        };
        make(ty.bits(self.checked.sigs.target), ty.signed(), value)
    }

    fn primitive_name(&self, name: &str, ty: Ty) -> String {
        if let Kind::Int(t) = self.tys.kind(ty)
            && t != IntTy::U32
            && !matches!(name, "eq" | "lt" | "ne")
        {
            let base = match name {
                "shl32" => "shl",
                "shr32" => "shr",
                other => other,
            };
            return format!(
                "{base}_{}{}",
                if t.signed() { "i" } else { "u" },
                t.bits(self.checked.sigs.target)
            );
        }
        name.into()
    }

    /// `!c`, as a `case` on `c`.
    fn not(&mut self, c: Operand, at: Span) -> R<Operand> {
        let t = self.temp(CTy::Bool);
        self.emit_conditional(
            c,
            Stmt::Assign(Place::Loc(t.clone()), RVal::Use(Operand::Bool(false))),
            Stmt::Assign(Place::Loc(t.clone()), RVal::Use(Operand::Bool(true))),
            true,
            at,
        )?;
        Ok(Operand::Move(Place::Loc(t)))
    }

    fn operator(&self, n: Node<'_>) -> String {
        let toks: Vec<Node<'_>> = n.children().filter(|c| c.is_token()).collect();
        match (toks.first(), toks.last()) {
            (Some(a), Some(b)) => {
                self.text[a.span().start as usize..b.span().end as usize].to_string()
            }
            _ => String::new(),
        }
    }

    /// Read a place operand before evaluating the next operand's effects.
    fn snapshot_scalar(&mut self, value: Operand, ty: CTy) -> Operand {
        if matches!(value, Operand::Copy(_) | Operand::Move(_)) {
            let saved = self.temp(ty);
            self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(value)));
            Operand::Move(Place::Loc(saved))
        } else {
            value
        }
    }

    fn binary(&mut self, e: Node<'a>) -> R<RVal> {
        let parts = exprs(e);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return Err(ny(e.span(), "here", "this operation"));
        };
        let op = self.operator(e);
        // the operands of `&&` and `||` are evaluated only as far as needed
        if op == "&&" || op == "||" {
            let a = self.operand(l)?;
            let t = self.temp(CTy::Bool);
            let dst = Place::Loc(t.clone());
            let before_rhs = self
                .tracks_permissions
                .then(|| self.charter_permissions.clone());
            self.open();
            let b = self.operand(r)?;
            self.emit(Stmt::Assign(dst.clone(), RVal::Use(b)));
            let rest = self.close(false);
            if let Some(before_rhs) = before_rhs {
                self.join_permissions(before_rhs, false, false, e.span())?;
            }
            let short = Stmt::Assign(dst, RVal::Use(Operand::Bool(op == "||")));
            let (then, els) = if op == "&&" {
                (rest, short)
            } else {
                (short, rest)
            };
            self.emit_conditional(a, then, els, true, e.span())?;
            return Ok(RVal::Use(Operand::Move(Place::Loc(t))));
        }
        if matches!(op.as_str(), "==" | "!=")
            && let Some(call) = self.body.calls.get(&e.index())
        {
            self.check_std_source(call.function, e.span())?;
            let target = self.call_target(call, e.span())?;
            let permissions = self.lifetime_arguments(call.function, e)?;
            return self.equality_call(e, l, r, target, permissions, op == "!=");
        }
        let ty = self.ty_of(l)?;
        if !matches!(self.tys.kind(ty), Kind::Int(_) | Kind::Bool | Kind::Char) {
            return Err(ny(
                e.span(),
                "here",
                "an operator on a type other than an integer or `bool`",
            ));
        }
        let a = self.operand(l)?;
        let a = if operand_effects(r) {
            let core = self.core_ty(ty, l.span())?;
            self.snapshot_scalar(a, core)
        } else {
            a
        };
        let b = self.operand(r)?;
        let suffix = match self.tys.kind(ty) {
            Kind::Int(t) if t != IntTy::U32 => Some(format!(
                "{}{}",
                if t.signed() { "i" } else { "u" },
                t.bits(self.checked.sigs.target)
            )),
            _ => None,
        };
        let prim = |name: &str, x: Operand, y: Operand| {
            let name = if let Some(suffix) = &suffix
                && !matches!(name, "eq" | "lt" | "ne")
            {
                let base = match name {
                    "shl32" => "shl",
                    "shr32" => "shr",
                    other => other,
                };
                format!("{base}_{suffix}")
            } else {
                name.into()
            };
            RVal::Prim(name, x, y)
        };
        Ok(match op.as_str() {
            "+" => prim("add", a, b),
            "-" => prim("sub", a, b),
            "*" => prim("mul", a, b),
            "/" => prim("div", a, b),
            "%" => prim("mod", a, b),
            "<<" => prim("shl32", a, b),
            ">>" => prim("shr32", a, b),
            "&" => prim("band", a, b),
            "|" => prim("bor", a, b),
            "^" => prim("bxor", a, b),
            "==" => prim("eq", a, b),
            // Preserve the inequality fact for proved division/remainder.
            "!=" => prim("ne", a, b),
            "<" => prim("lt", a, b),
            ">" => prim("lt", b, a),
            "<=" | ">=" => {
                // `a <= b` is `!(b < a)`, and `a >= b` is `!(a < b)`
                let (x, y) = if op == "<=" { (b, a) } else { (a, b) };
                let t = self.temp(CTy::Bool);
                self.emit(Stmt::Assign(Place::Loc(t.clone()), prim("lt", x, y)));
                RVal::Use(self.not(Operand::Move(Place::Loc(t)), e.span())?)
            }
            _ => return Err(ny(e.span(), "here", &format!("the operator `{op}`"))),
        })
    }

    fn equality_call(
        &mut self,
        expression: Node<'a>,
        left: Node<'a>,
        right: Node<'a>,
        target: proverb_core::CallTarget,
        permissions: Vec<proverb_core::LArg>,
        negate: bool,
    ) -> R<RVal> {
        let mut lhs = self.comparison_place(left)?;
        // The left place is already borrowed while the right operand
        // evaluates. Simple place arguments can share just the call's holds.
        let hold = if self.is_place(left) && (!self.is_place(right) || operand_effects(right)) {
            self.prepare_place_hold(&lhs, Mode::Shr, left.span())?;
            let name = self.fresh_name();
            self.emit_place_hold(
                name.clone(),
                lhs,
                Mode::Shr,
                left.text(self.text),
                left,
                left.span(),
            );
            lhs = Place::Loc(name);
            Some(self.aliases.len() - 1)
        } else {
            None
        };
        let rhs = self.comparison_place(right)?;
        let call = RVal::Instance(
            target,
            vec![Arg::Shr(lhs), Arg::Shr(rhs)],
            permissions,
            vec![],
        );
        if hold.is_none() && !negate {
            return Ok(call);
        }
        let result = Place::Loc(self.temp(CTy::Bool));
        self.emit(Stmt::Assign(result.clone(), call));
        if let Some(index) = hold {
            self.release_alias(index, expression.span(), false)?;
            self.aliases.remove(index);
        }
        let result = Operand::Move(result);
        Ok(RVal::Use(if negate {
            self.not(result, expression.span())?
        } else {
            result
        }))
    }

    fn comparison_place(&mut self, operand: Node<'a>) -> R<Place> {
        if self.is_place(operand) {
            return self.borrowed_argument_place(operand, Mode::Shr);
        }
        let ty = self.core_ty(self.ty_of(operand)?, operand.span())?;
        let place = Place::Loc(self.temp(ty));
        self.compute_into(operand, place.clone())?;
        Ok(place)
    }

    fn args(
        &mut self,
        call: Node<'a>,
        f: &FnSig,
        ordinary_needs: &[Param],
    ) -> R<(Vec<Arg>, Vec<proverb_core::LArg>)> {
        let written = call.child(K::Args).map(exprs).unwrap_or_default();
        let has_proofs = crate::has_proof_inputs(f);
        if (has_proofs || !ordinary_needs.is_empty()) && written.len() != f.params.len() {
            return Err(ny(call.span(), "called here", "this call's argument list"));
        }
        let interner = &self.tys.sigs.interner;
        let mut formals = f
            .receiver
            .iter()
            .map(|(mode, _)| (*mode, None, false))
            .chain(f.params.iter().map(|p| {
                let is_permission = !ordinary_needs.is_empty()
                    && matches!(
                        interner.global_kind(p.ty),
                        Kind::Std(proverb_types::Std::Alive, _)
                    );
                (p.mode, p.proof_type, is_permission)
            }));
        let mut needs = ordinary_needs.iter();
        let pending = self.argument_permissions.len();
        let mut runtime = Vec::with_capacity(written.len());
        let mut proofs = Vec::new();
        let mut explicit = false;
        let mut pending_captures = Vec::new();
        let last_runtime = has_proofs
            .then(|| f.params.iter().rposition(|p| p.proof_type.is_none()))
            .flatten();
        for (position, argument) in written.into_iter().enumerate() {
            let (mode, proof, is_permission) = formals.next().unwrap_or((Mode::Val, None, false));
            if has_proofs && proof.is_some() {
                proofs.push(argument.index());
                if argument.kind() != K::Hole {
                    explicit = true;
                    if last_runtime.is_some_and(|last| position < last) {
                        // Keep this boundary only if a later argument actually
                        // emits code. Other witnesses use the call-site context.
                        pending_captures.push(argument.index());
                        self.proof_event(
                            ProofEvent::CaptureArgument(argument.index()),
                            argument.span(),
                        )?;
                    }
                }
            } else {
                let before = self.blocks.last().unwrap().len();
                if is_permission {
                    let need = needs.next().expect("ordinary permission in the signature");
                    let permission = self.charter_argument(
                        need.mode,
                        &need.ty,
                        Some(argument),
                        &[],
                        argument.span(),
                    )?;
                    self.argument_permissions
                        .push(permission_flow::argument(need.mode, permission));
                } else {
                    runtime.push(self.arg(argument, mode)?);
                }
                if self.blocks.last().unwrap().len() != before {
                    self.captured_arguments.extend(pending_captures.drain(..));
                }
            }
        }
        if explicit {
            if !self.typed_proofs || self.pending_call_proofs.is_some() {
                return Err(ny(
                    call.span(),
                    "called here",
                    "a call witness without its typed proof site",
                ));
            }
            let decl = self.resolved.world.file(f.file).parsed.tree.node(f.node);
            self.pending_call_proofs = Some((
                call.index(),
                CallWitnesses {
                    arguments: proofs,
                    written_requirement: decl
                        .child(K::Needs)
                        .is_some_and(crate::logic::has_proof_item),
                },
            ));
        }
        Ok((runtime, self.argument_permissions.split_off(pending)))
    }

    /// Attach witnesses after evaluating arguments and immediately before the
    /// checked call, including calls emitted solely for their effects.
    fn emit_assignment(&mut self, source: Node<'a>, dst: Place, value: RVal) -> R<()> {
        self.attach_call_proofs(source, &value)?;
        self.emit(Stmt::Assign(dst, value));
        if !self.call_unit_temporaries.is_empty() {
            for temporary in std::mem::take(&mut self.call_unit_temporaries)
                .into_iter()
                .rev()
            {
                self.emit(Stmt::End(temporary));
            }
        }
        Ok(())
    }

    fn attach_call_proofs(&mut self, source: Node<'a>, value: &RVal) -> R<()> {
        if let Some((call, proofs)) = self.pending_call_proofs.take() {
            if call != source.index() || !matches!(value, RVal::Call(..) | RVal::Instance(..)) {
                return Err(ny(
                    source.span(),
                    "here",
                    "a witness attached to a different call",
                ));
            }
            self.proof_event(
                ProofEvent::CallProofs {
                    call: Box::new(value.clone()),
                    proofs,
                },
                source.span(),
            )?;
        }
        Ok(())
    }

    fn arg(&mut self, a: Node<'a>, mode: Mode) -> R<Arg> {
        let inner = if a.kind() == K::RefExpr {
            first_expr(a)
        } else {
            Some(a)
        };
        let inner = inner.ok_or_else(|| ny(a.span(), "here", "this argument"))?;
        if mode == Mode::Val {
            return Ok(Arg::Val(self.operand(inner)?));
        }
        let place = self.borrowed_argument_place(inner, mode)?;
        Ok(if mode == Mode::Shr {
            Arg::Shr(place)
        } else {
            Arg::Mut(place)
        })
    }

    fn borrowed_argument_place(&mut self, inner: Node<'a>, mode: Mode) -> R<Place> {
        let p = self.place(inner)?;
        self.check_borrowed_argument(inner, mode, p)
    }

    fn check_borrowed_argument(&mut self, inner: Node<'a>, mode: Mode, p: Place) -> R<Place> {
        if matches!(p, Place::Stat(_)) && mode == Mode::Mut {
            return Err(ny(
                inner.span(),
                "the literal is immutable",
                "a mutable borrow of text",
            ));
        }
        let kind = if mode == Mode::Mut {
            Use::Change
        } else {
            Use::Read
        };
        self.check_use(&p, kind, inner.span())?;
        if !self.aliases.is_empty()
            && let Some(from) = self.opened.get(root(&p)).and_then(|m| m.get(WHOLE))
        {
            let x = self.source_name(root(&p));
            return Err(Box::new(crate::codes::used_moved(&x, inner.span(), *from)));
        }
        // Borrowing a local uses it as a whole. The represented source fields
        // have no logical siblings, so the core updates their parent directly.
        if let Place::Loc(x) = &p {
            self.whole(x, inner.span())?;
        }
        Ok(p)
    }

    fn fn_called(&self, call: Node<'_>) -> Option<(FnId, &'a FnSig)> {
        if let Some(selected) = self.body.calls.get(&call.index()) {
            return Some((
                selected.function,
                &self.checked.sigs.fns[selected.function.0 as usize],
            ));
        }
        let callee = first_expr(call)?;
        if callee.kind() != K::PathExpr {
            return None;
        }
        let names = segments(callee);
        let last = *names.last()?;
        let sigs = &self.checked.sigs;
        match self.def(last)? {
            Def::Local(l) => sigs
                .local_fns
                .get(&(self.file, l.decl))
                .map(|f| (*f, &sigs.fns[f.0 as usize])),
            Def::Item(id) => sigs
                .fn_of_item
                .get(&id)
                .map(|f| (*f, &sigs.fns[f.0 as usize])),
            Def::Member if names.len() >= 2 => {
                let base = self.def(names[names.len() - 2])?;
                let Def::Item(adt) = base else { return None };
                let name = last.text(self.text);
                sigs.impls_of
                    .get(&adt)?
                    .iter()
                    .flat_map(|i| sigs.impls[i.0 as usize].methods.iter())
                    .find(|f| sigs.fns[f.0 as usize].name == name)
                    .map(|f| (*f, &sigs.fns[f.0 as usize]))
            }
            _ => None,
        }
    }

    /// A referenced std declaration needs a selected source body or a
    /// separately implemented intrinsic before it can become a core call.
    fn check_std_source(&self, f: FnId, at: Span) -> R<()> {
        let file = self.checked.sigs.fns[f.0 as usize].file;
        if self
            .resolved
            .world
            .in_std(self.resolved.world.file(file).module)
            && !self.tys.names.fns.contains_key(&f)
        {
            return Err(ny(
                at,
                "called here",
                "a call of a function of the standard library",
            ));
        }
        Ok(())
    }

    fn call(&mut self, e: Node<'a>) -> R<RVal> {
        self.call_with_permissions(e, None, None, None)
    }

    fn call_with_permissions(
        &mut self,
        e: Node<'a>,
        permission_arguments: Option<Node<'a>>,
        permission_bindings: Option<Node<'a>>,
        ordinary_permission_result: Option<String>,
    ) -> R<RVal> {
        let callee = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this call"))?;
        let path_segments: Vec<_> = callee
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .collect();
        let checked_call = self.body.calls.get(&e.index());
        let trait_owner = checked_call
            .and_then(|call| self.checked.sigs.fns[call.function.0 as usize].trait_owner);
        if path_segments.iter().enumerate().any(|(i, n)| {
            if n.child(K::GenericArgs).is_none() {
                return false;
            }
            let member = i + 1 == path_segments.len();
            let trait_prefix = i + 2 == path_segments.len()
                && trait_owner.is_some_and(|id| {
                    n.child(K::Ident)
                        .is_some_and(|name| self.def(name) == Some(Def::Item(id)))
                });
            checked_call.is_none() || !(member || trait_prefix)
        }) {
            return Err(ny(
                callee.span(),
                "explicit type arguments",
                "a call whose explicit generic arguments have not been retained by type checking",
            ));
        }
        // `assert(c)`, of `std::ops`
        if callee.kind() == K::PathExpr
            && let Some(last) = segments(callee).last().copied()
            && let Some(Def::Item(id)) = self.def(last)
            && self.resolved.world.is_std_item(id, "ops", "assert")
        {
            let args: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
            let [c] = args.as_slice() else {
                return Err(ny(e.span(), "here", "this call of `assert`"));
            };
            let c = self.operand(*c)?;
            self.emit(Stmt::Assert(c));
            return Ok(RVal::Use(Operand::Unit));
        }
        if callee.kind() == K::PathExpr
            && let [base, method] = segments(callee).as_slice()
            && let Some(Def::Builtin(id)) = self.def(*base)
            && proverb_resolve::names::BUILTIN[id as usize].0 == "char"
            && method.text(self.text) == "from"
        {
            let args = e.child(K::Args).map(exprs).unwrap_or_default();
            let [code] = args.as_slice() else {
                return Err(ny(e.span(), "here", "this character conversion"));
            };
            return Ok(RVal::Unary(
                proverb_core::UnaryOp::CharFrom,
                self.operand(*code)?,
            ));
        }
        if callee.kind() == K::PathExpr
            && let [base, method] = segments(callee).as_slice()
            && let Some(Def::Builtin(id)) = self.def(*base)
            && matches!(
                proverb_resolve::names::BUILTIN[id as usize].0,
                "f32" | "f64"
            )
            && method.text(self.text) == "from_bits"
        {
            let args = e.child(K::Args).map(exprs).unwrap_or_default();
            let [bits] = args.as_slice() else {
                return Err(ny(e.span(), "here", "this bit conversion"));
            };
            return Ok(RVal::Unary(
                proverb_core::UnaryOp::FloatFromBits,
                self.operand(*bits)?,
            ));
        }
        // a variant with a payload
        if callee.kind() == K::PathExpr
            && let Some(last) = segments(callee).last().copied()
            && let Some(Def::Variant(id, v)) = self.def(last)
        {
            let enum_name = self
                .tys
                .names
                .items
                .get(&id)
                .cloned()
                .ok_or_else(|| ny(e.span(), "here", "a value of this enum"))?;
            let variant = self.checked.sigs.adts[&id].variants[v as usize]
                .name
                .clone();
            let args: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
            let mut ops = Vec::new();
            for a in args {
                ops.push(self.operand(a)?);
            }
            return if self.checked.sigs.adts[&id].generics.is_empty() {
                Ok(RVal::Enum(enum_name, variant, ops))
            } else {
                Ok(RVal::Variant(
                    self.core_ty(self.ty_of(e)?, e.span())?,
                    variant,
                    ops,
                ))
            };
        }
        let (fid, f) = self.fn_called(e).ok_or_else(|| {
            ny(
                callee.span(),
                "called here",
                "a call of something other than a function of the program",
            )
        })?;
        self.check_std_source(fid, callee.span())?;
        if f.permission_step {
            if self.tys.names.deed_steps.contains(&fid.0) {
                return Err(ny(
                    e.span(),
                    "called here",
                    "a primitive deed call in runtime code",
                ));
            }
            self.permission_step_call(
                fid,
                e,
                permission_arguments,
                permission_bindings,
                ordinary_permission_result,
            )?;
            return Ok(RVal::Use(Operand::Unit));
        }
        if self.checked.sigs.fns[self.current.0 as usize].permission_step {
            return Err(ny(
                e.span(),
                "this runtime call",
                "a runtime call inside a permission step",
            ));
        }
        let ordinary_needs = self.ordinary_needs_at_call(fid, e)?;
        let (mut args, ordinary_permissions) = self.args(e, f, &ordinary_needs)?;
        let unit_temporaries = self.unit_arguments(f, permission_arguments, &mut args)?;
        let permission_arguments = permission_arguments.filter(|list| {
            list.kind() != K::NamedPerms
                && (f.unit_needs.is_empty() || exprs(*list).len() != f.unit_needs.len())
        });
        let (permissions, outputs) = self.call_permissions(
            fid,
            e,
            permission_arguments,
            permission_bindings,
            ordinary_permission_result,
            Some(ordinary_permissions),
        )?;
        let value = if !f.generics.is_empty()
            || f.trait_owner.is_some()
            || f.owner
                .is_some_and(|i| self.checked.sigs.impls[i.0 as usize].interface.is_some())
        {
            let call = self.body.calls.get(&e.index()).ok_or_else(|| {
                ny(
                    e.span(),
                    "called here",
                    "a generic call without retained type arguments",
                )
            })?;
            RVal::Instance(
                self.call_target(call, e.span())?,
                args,
                permissions,
                outputs,
            )
        } else {
            RVal::Call(self.tys.names.fns[&fid].clone(), args, permissions, outputs)
        };
        // The ordinary assignment consumes this call right after lowering it.
        // End its synthesized places there without an extra result copy.
        if !unit_temporaries.is_empty() {
            debug_assert!(self.call_unit_temporaries.is_empty());
            self.call_unit_temporaries = unit_temporaries;
        }
        Ok(value)
    }

    fn unit_arguments(
        &mut self,
        f: &FnSig,
        written: Option<Node<'a>>,
        args: &mut Vec<Arg>,
    ) -> R<Vec<String>> {
        if f.unit_needs.is_empty() {
            return Ok(Vec::new());
        }
        let supplied: Option<Vec<Option<Node<'_>>>> = match written {
            Some(list) if list.kind() == K::NamedPerms => {
                let file = self.resolved.world.file(f.file);
                let decl = file.parsed.tree.node(f.node);
                let labels = proverb_types::items::contract_entries(decl, K::Needs)
                    .map(|entry| entry.child(K::Ident).map(|name| name.text(&file.text)))
                    .collect::<Vec<_>>();
                Some(
                    crate::permissions::contract_labels(list, self.text, &labels)?
                        .into_iter()
                        .map(|entry| entry.and_then(first_expr))
                        .collect(),
                )
            }
            Some(list) => Some(exprs(list).into_iter().map(Some).collect()),
            None => None,
        };
        let mut temporaries = Vec::new();
        for need in &f.unit_needs {
            let expression = match &supplied {
                Some(supplied) => supplied.get(need.position).copied().ok_or_else(|| {
                    ny(
                        f.name_span,
                        "this contract",
                        "an incomplete positional contract list",
                    )
                })?,
                None => None,
            };
            let arg = if let Some(expression) = expression {
                let arg = self.arg(expression, need.mode)?;
                let conflict = |a: &Arg, b: &Arg| match (a, b) {
                    (Arg::Mut(a), Arg::Mut(b) | Arg::Shr(b)) | (Arg::Shr(a), Arg::Mut(b)) => a == b,
                    _ => false,
                };
                if args.iter().any(|earlier| conflict(earlier, &arg)) {
                    return Err(Box::new(
                        Diagnostic::new(
                            crate::codes::OVERLAPS_ALIAS,
                            "overlapping mutable contract arguments",
                            expression.span(),
                            "this place is already borrowed by the same call",
                        )
                        .help("pass distinct unit places or omit the argument list"),
                    ));
                }
                arg
            } else if need.mode == Mode::Val {
                Arg::Val(Operand::Unit)
            } else {
                let temporary = self.fresh_name();
                let place = Place::Loc(temporary.clone());
                self.emit(Stmt::Var(temporary.clone(), CTy::Unit));
                self.emit(Stmt::Assign(place.clone(), RVal::Use(Operand::Unit)));
                temporaries.push(temporary);
                match need.mode {
                    Mode::Shr => Arg::Shr(place),
                    Mode::Mut => Arg::Mut(place),
                    Mode::Val => unreachable!("value entries need no temporary"),
                }
            };
            args.push(arg);
        }
        Ok(temporaries)
    }

    fn lifetime_substitution(
        &self,
        target: FnId,
        call: Node<'a>,
        needs: &[Param],
    ) -> R<proverb_core::generics::substitute::Substitution> {
        let signature = &self.checked.sigs.fns[target.0 as usize];
        let Some((_, indices)) = self
            .body
            .calls
            .get(&call.index())
            .filter(|_| {
                needs.iter().all(|need| {
                    let Some(key) = crate::permissions::lifetime_key(&need.ty) else {
                        return false;
                    };
                    self.body
                        .call_input_indices
                        .get(&call.index())
                        .is_some_and(|indices| {
                            indices.iter().any(|&i| signature.generics[i].name == key)
                        })
                })
            })
            .and_then(|applied| self.tys.arguments(&signature.generics, &applied.arguments))
        else {
            return Err(Box::new(
                Diagnostic::new(
                    crate::codes::UNDETERMINED_NEED,
                    format!(
                        "cannot determine the lifetime that `{}` needs",
                        signature.name
                    ),
                    call.span(),
                    "the call does not fix the lifetime key",
                )
                .help("write the lifetime as a generic argument"),
            ));
        };
        Ok(proverb_core::generics::substitute::Substitution {
            indices: crate::logical_parameters(&signature.generics)
                .into_iter()
                .zip(indices)
                .collect(),
            ..Default::default()
        })
    }

    fn lifetime_arguments(&self, target: FnId, call: Node<'a>) -> R<Vec<proverb_core::LArg>> {
        let Some(needs) = self.tys.names.lifetime_needs.get(&target) else {
            return Ok(vec![]);
        };
        let subst = self.lifetime_substitution(target, call, needs)?;
        let available = self
            .tys
            .names
            .lifetime_needs
            .get(&self.current)
            .map(Vec::as_slice)
            .unwrap_or_default();
        needs
            .iter()
            .map(|need| {
                let expected = subst.ty(&need.ty);
                // Alive records only its key, so shared borrows of the same
                // exact capability are interchangeable. Prefer the newest
                // unnamed capability, including those introduced by scopes.
                let in_scope = self
                    .aliases
                    .iter()
                    .rev()
                    .filter_map(|alias| alias.lifetime.as_ref())
                    .find(|scope| {
                        proverb_core::intrinsics::alive(Term::Var(scope.key.clone())) == expected
                    })
                    .map(|scope| &scope.token);
                let supplied = available.iter().rev().filter(|deed| deed.ty == expected);
                let candidate = in_scope.or_else(|| {
                    supplied
                        .clone()
                        .find(|deed| deed.name.starts_with("$alive "))
                        .or_else(|| supplied.clone().next())
                        .map(|deed| &deed.name)
                });
                let Some(candidate) = candidate else {
                    return Err(Box::new(Diagnostic::new(
                        crate::codes::PERMISSION_NOT_IN_SCOPE,
                        "this call needs an Alive permission for its lifetime",
                        call.span(),
                        "no matching permission in scope",
                    )));
                };
                Ok(proverb_core::LArg::Shr(candidate.clone()))
            })
            .collect()
    }

    fn call_target(&self, call: &proverb_types::BodyCall, at: Span) -> R<proverb_core::CallTarget> {
        use proverb_core::CallTarget;
        let f = &self.checked.sigs.fns[call.function.0 as usize];
        let (types, indices) = self
            .tys
            .arguments(&f.generics, &call.arguments)
            .ok_or_else(|| {
                ny(
                    at,
                    "called here",
                    "an unresolved type or logical argument of this call",
                )
            })?;
        if let Some(target) = self.tys.member_target(f, &types, vec![], at)? {
            if !indices.is_empty() {
                return Err(ny(
                    at,
                    "called here",
                    "a member call with logical arguments",
                ));
            }
            return Ok(target);
        }
        Ok(CallTarget::Function(
            self.tys.names.fns[&call.function].clone(),
            types,
            indices,
        ))
    }

    fn is_len_call(&self, call: Node<'_>, name: Node<'_>) -> bool {
        name.text(self.text) == "len"
            && call.child(K::Args).is_some_and(|a| first_expr(a).is_none())
    }

    fn method_call(&mut self, e: Node<'a>) -> R<RVal> {
        let recv = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this call"))?;
        let name_tok = e
            .children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| c.kind() == K::Ident)
            .ok_or_else(|| ny(e.span(), "here", "this call"))?;
        if self.is_len_call(e, name_tok)
            && matches!(
                self.tys.kind(self.ty_of(recv)?),
                Kind::Array(..) | Kind::Slice(_) | Kind::Str
            )
        {
            let place = self.place(recv)?;
            self.check_use(&place, Use::Read, recv.span())?;
            if let Place::Loc(x) = &place {
                self.whole(x, recv.span())?;
            }
            return Ok(RVal::Len(place));
        }
        if name_tok.text(self.text) == "to_bits"
            && matches!(self.tys.kind(self.ty_of(recv)?), Kind::Float(_))
            && e.child(K::Args)
                .is_some_and(|args| first_expr(args).is_none())
        {
            return Ok(RVal::Unary(
                proverb_core::UnaryOp::FloatToBits,
                self.operand(recv)?,
            ));
        }
        let sigs = &self.checked.sigs;
        let found = self
            .body
            .calls
            .get(&e.index())
            .map(|c| c.function)
            .ok_or_else(|| {
                ny(
                    name_tok.span(),
                    "here",
                    "a method without retained checked declaration identity",
                )
            })?;
        self.check_std_source(found, name_tok.span())?;
        let f = &sigs.fns[found.0 as usize];
        let Some((mode, _)) = f.receiver else {
            return Err(ny(name_tok.span(), "here", "this call"));
        };
        let mut args = vec![self.arg(recv, mode)?];
        let rest: Vec<Node<'a>> = e.child(K::Args).map(exprs).unwrap_or_default();
        for (a, p) in rest.into_iter().zip(&f.params) {
            args.push(self.arg(a, p.mode)?);
        }
        let (permissions, outputs) = self.call_permissions(found, e, None, None, None, None)?;
        if !f.generics.is_empty()
            || f.trait_owner.is_some()
            || f.owner
                .is_some_and(|i| self.checked.sigs.impls[i.0 as usize].interface.is_some())
        {
            let call = self.body.calls.get(&e.index()).ok_or_else(|| {
                ny(
                    e.span(),
                    "called here",
                    "a generic method without retained type arguments",
                )
            })?;
            return Ok(RVal::Instance(
                self.call_target(call, e.span())?,
                args,
                permissions,
                outputs,
            ));
        }
        Ok(RVal::Call(
            self.tys.names.fns[&found].clone(),
            args,
            permissions,
            outputs,
        ))
    }

    fn struct_expr(&mut self, e: Node<'a>) -> R<RVal> {
        let ty = self.ty_of(e)?;
        let Kind::Adt(id, _) = self.tys.kind(ty) else {
            return Err(ny(e.span(), "here", "this struct"));
        };
        if self.tys.names.deed_records.contains(&id) {
            return Err(ny(
                e.span(),
                "this struct",
                "a deed record constructor outside a local binding",
            ));
        }
        let name = self
            .tys
            .names
            .items
            .get(&id)
            .cloned()
            .ok_or_else(|| ny(e.span(), "here", "a value of this struct"))?;
        let adt = &self.checked.sigs.adts[&id];
        if adt.fields.iter().any(|f| {
            matches!(
                self.checked.sigs.interner.global_kind(f.ty),
                Kind::Std(proverb_types::Std::Alive, _)
            )
        }) {
            return self.construct_permission_struct(e, ty, id);
        }
        let mut given: HashMap<String, Operand> = HashMap::default();
        for init in e.children().filter(|c| c.kind() == K::FieldInit) {
            let Some(fname) = init.child(K::Ident) else {
                continue;
            };
            let fname = fname.text(self.text).to_string();
            let value = match first_expr(init) {
                Some(v) => self.operand(v)?,
                None => {
                    // `name` alone is the local of that name
                    let tok = init.child(K::Ident).expect("checked above");
                    let decl = match self.def(tok) {
                        Some(Def::Local(l)) => l.decl,
                        _ => return Err(ny(init.span(), "here", "this field")),
                    };
                    let x = self.name_of(decl, init.span())?;
                    let fty = self
                        .body
                        .locals
                        .get(&decl)
                        .map(|l| l.ty)
                        .ok_or_else(|| ny(init.span(), "here", "this field"))?;
                    self.place_operand(Place::Loc(x), fty, tok.span())?
                }
            };
            given.insert(fname, value);
        }
        // in the order the struct declares its fields
        let fields = adt
            .fields
            .iter()
            .filter(|f| !f.logical)
            .filter_map(|f| given.remove(&f.name).map(|v| (f.name.clone(), v)))
            .collect();
        if adt.generics.is_empty() {
            Ok(RVal::Struct(name, fields))
        } else {
            Ok(RVal::Construct(self.core_ty(ty, e.span())?, fields))
        }
    }

    fn unit_variant(&mut self, e: Node<'a>) -> R<RVal> {
        let last = segments(e)
            .last()
            .copied()
            .ok_or_else(|| ny(e.span(), "here", "this name"))?;
        match self.def(last) {
            Some(Def::Variant(id, v)) => {
                let enum_name = self
                    .tys
                    .names
                    .items
                    .get(&id)
                    .cloned()
                    .ok_or_else(|| ny(e.span(), "here", "a value of this enum"))?;
                let variant = self.checked.sigs.adts[&id].variants[v as usize]
                    .name
                    .clone();
                if self.checked.sigs.adts[&id].generics.is_empty() {
                    Ok(RVal::Enum(enum_name, variant, Vec::new()))
                } else {
                    Ok(RVal::Variant(
                        self.core_ty(self.ty_of(e)?, e.span())?,
                        variant,
                        Vec::new(),
                    ))
                }
            }
            _ => Err(ny(
                e.span(),
                "here",
                "a use of a name that is not a local or a variant",
            )),
        }
    }

    // ---- statements --------------------------------------------------------

    /// Keep the source controller's fork/arm/join boundaries explicit even for
    /// Boolean operators lowered without source blocks.
    fn emit_conditional(
        &mut self,
        test: Operand,
        yes: Stmt,
        no: Stmt,
        continuing: bool,
        at: Span,
    ) -> R<()> {
        if !self.typed_proofs {
            self.emit(Stmt::Ite(test, Box::new(yes), Box::new(no)));
            return Ok(());
        }
        let branch = self
            .proof_markers
            .branch_id()
            .map_err(|message| Box::new(crate::codes::core_rejected(at, &message)))?;
        self.proof_event(ProofEvent::Fork(branch), at)?;
        let mut arm = |tag, body| -> R<Stmt> {
            let marker = self
                .proof_markers
                .insert(ProofEvent::Arm(branch, tag), &mut self.taken)
                .map_err(|message| Box::new(crate::codes::core_rejected(at, &message)))?;
            Ok(Stmt::Block(vec![marker, body]))
        };
        let yes = arm(true, yes)?;
        let no = arm(false, no)?;
        self.emit(Stmt::Ite(test, Box::new(yes), Box::new(no)));
        if continuing {
            self.proof_event(ProofEvent::Join(branch), at)?;
        }
        Ok(())
    }

    fn proof_event(&mut self, event: ProofEvent, at: Span) -> R<()> {
        let marker = self
            .proof_markers
            .insert(event, &mut self.taken)
            .map_err(|message| Box::new(crate::codes::core_rejected(at, &message)))?;
        self.emit(marker);
        Ok(())
    }
    fn proof_enter(&mut self, block: Node<'a>) -> R<bool> {
        if self.proof_root.is_none() || self.proof_root == Some(block.index()) {
            return Ok(false);
        }
        let scope = block.index() + 1;
        self.proof_event(
            ProofEvent::Enter {
                parent: *self.proof_scopes.last().unwrap(),
                scope,
            },
            block.span(),
        )?;
        self.proof_scopes.push(scope);
        Ok(true)
    }
    fn proof_leave(&mut self, block: Node<'a>, entered: bool, ended: bool) -> R<()> {
        if entered {
            let scope = self.proof_scopes.pop().unwrap();
            if !ended || !self.typed_proofs {
                self.proof_event(ProofEvent::Leave(scope), block.span())?;
            }
        }
        Ok(())
    }
    /// Return inside each source tail branch, before its lexical proof scope
    /// ends. Later cleanup may rearrange runtime statements, never proof sites.
    fn block_return(&mut self, block: Node<'a>) -> R<()> {
        let entered = self.proof_enter(block)?;
        let statements: Vec<_> = block.children().filter(|n| !n.is_token()).collect();
        let tail = statements
            .last()
            .copied()
            .filter(|n| n.kind() == K::ExprStmt && n.child(K::Semi).is_none());
        let mut ended = false;
        for (index, statement) in statements.iter().enumerate() {
            if tail.is_some_and(|t| t.index() == statement.index()) {
                break;
            }
            let start = (self.blocks.len() == 1).then(|| self.blocks[0].len());
            let continuing = self.statement(*statement)?;
            if let Some(start) = start {
                self.proof_origins
                    .push((start..self.blocks[0].len(), statement.span()));
            }
            if !continuing {
                reject_unvisited_proofs(
                    self.resolved,
                    self.checked,
                    self.body,
                    self.file,
                    &statements[index + 1..],
                )?;
                ended = true;
                break;
            }
        }
        if !ended {
            if let Some(value) = tail.and_then(first_expr) {
                self.return_expr(value)?;
            } else {
                self.release(0, block_end(block), true)?;
                self.returning(block_end(block))?;
                self.proof_event(ProofEvent::Return, block_end(block))?;
                self.emit_return(Operand::Unit, block_end(block))?;
            }
        }
        self.proof_leave(block, entered, true)
    }
    fn return_expr(&mut self, value: Node<'a>) -> R<()> {
        match value.kind() {
            K::ParenExpr => self.return_expr(
                first_expr(value)
                    .ok_or_else(|| ny(value.span(), "here", "this return expression"))?,
            ),
            K::Block => self.block_return(value),
            K::UsingExpr => {
                self.open();
                let block = self.scoped_expression(value)?;
                self.block_return(block)?;
                let body = self.close(true);
                self.emit(body);
                Ok(())
            }
            K::MatchExpr => self.match_body(value, None, true),
            K::IfExpr => {
                let (condition, yes, no) = value
                    .conditional_parts()
                    .ok_or_else(|| ny(value.span(), "here", "this conditional"))?;
                let test = self.operand(condition)?;
                let deferred = self.deferred.clone();
                self.settle();
                let opened = self.opened.clone();
                let permissions = self
                    .tracks_permissions
                    .then(|| self.charter_permissions.clone());
                self.open();
                self.block_return(yes)?;
                let yes = self.end_branch(true);
                self.deferred = deferred.clone();
                self.opened = opened.clone();
                if let Some(permissions) = &permissions {
                    self.charter_permissions.clone_from(permissions);
                }
                self.open();
                if let Some(no) = no {
                    self.return_expr(no)?;
                } else {
                    self.release(0, value.span(), false)?;
                    self.returning(value.span())?;
                    self.proof_event(ProofEvent::Return, value.span())?;
                    self.emit_return(Operand::Unit, value.span())?;
                }
                let no = self.end_branch(true);
                self.deferred = deferred;
                self.opened = opened;
                if let Some(permissions) = permissions {
                    self.charter_permissions = permissions;
                }
                self.emit_conditional(test, yes, no, false, value.span())?;
                Ok(())
            }
            _ => {
                let ty = self.ty_of(value)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(value)
                } else if let Some(operand) = self.tail_runtime_deed_call(value)? {
                    self.ret(operand, ty, value.span())?;
                    if self
                        .runtime_deed_result
                        .is_some_and(|shape| shape.count > 0)
                    {
                        self.mark_deed_return(value);
                    }
                    Ok(())
                } else if let Some(shape) = self.runtime_deed_result.filter(|shape| shape.count > 0)
                {
                    self.return_runtime_deed(value, shape)
                } else if self
                    .tys
                    .names
                    .ordinary_permissions
                    .get(&self.current)
                    .is_some_and(|p| p.output)
                {
                    self.return_permission(value)
                } else {
                    let operand = self.operand(value)?;
                    self.ret(operand, ty, value.span())
                }
            }
        }
    }

    fn return_runtime_deed(&mut self, value: Node<'a>, shape: RuntimeResult) -> R<()> {
        let parts = if shape.count == 1 {
            vec![value]
        } else if value.kind() == K::TupleExpr {
            exprs(value)
        } else {
            return Err(ny(
                value.span(),
                "this return",
                "a mixed deed return without a tuple expression",
            ));
        };
        if parts.len() != shape.count {
            return Err(ny(
                value.span(),
                "this return",
                "this runtime deed result tuple",
            ));
        }
        let (operand, ty) = if let Some((position, ty)) = shape.data {
            let value = parts[position];
            let operand = if self.deed_record_type(value).is_some() {
                self.deed_record_operand(value)?
            } else {
                self.operand(value)?
            };
            (operand, ty)
        } else {
            (Operand::Unit, self.ty_of(value)?)
        };
        self.ret(operand, ty, value.span())?;
        self.mark_deed_return(value);
        Ok(())
    }

    fn mark_deed_return(&mut self, value: Node<'a>) {
        let marker = self.charter_site(value, Vec::new(), None, Some(RuntimeDeedSite::Return));
        let Some(Stmt::Ret(_, names)) = self.blocks.last_mut().and_then(|code| code.last_mut())
        else {
            unreachable!("a runtime deed return emitted a return statement");
        };
        names.push(marker);
    }

    /// A value block computes its tail directly into the destination. This
    /// retains terminal control flow instead of inserting an extra result
    /// transfer after a join. Alias cleanup still follows value extraction.
    fn block_into(&mut self, block: Node<'a>, dst: Place) -> R<bool> {
        let permissions = self
            .tracks_permissions
            .then(|| self.charter_permissions.clone());
        let entered = self.proof_enter(block)?;
        let result = self.block_into_inner(block, dst)?;
        if !result && let Some(permissions) = permissions {
            self.check_scope_permissions(&permissions, block_end(block))?;
        }
        self.proof_leave(block, entered, result)?;
        Ok(result)
    }
    fn block_into_inner(&mut self, block: Node<'a>, dst: Place) -> R<bool> {
        let stmts: Vec<_> = block.children().filter(|c| !c.is_token()).collect();
        let tail = stmts
            .last()
            .copied()
            .filter(|s| s.kind() == K::ExprStmt && s.child(K::Semi).is_none());
        for (index, s) in stmts.iter().enumerate() {
            if tail.is_some_and(|t| t.index() == s.index()) {
                break;
            }
            if !self.statement(*s)? {
                reject_unvisited_proofs(
                    self.resolved,
                    self.checked,
                    self.body,
                    self.file,
                    &stmts[index + 1..],
                )?;
                return Ok(true);
            }
        }
        match tail.and_then(first_expr) {
            Some(e) => {
                let ty = self.ty_of(e)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(e)?;
                    return Ok(true);
                }
                let depth = self.scopes.len();
                if self.aliases.iter().any(|a| a.depth >= depth) {
                    let value = self.operand(e)?;
                    let value = self.unalias(value, ty, depth, e.span())?;
                    self.release(depth, block_end(block), true)?;
                    self.aliases.retain(|a| a.depth < depth);
                    self.emit(Stmt::Assign(dst, RVal::Use(value)));
                } else {
                    self.compute_into(e, dst)?;
                }
            }
            None => {
                let depth = self.scopes.len();
                self.release(depth, block_end(block), true)?;
                self.aliases.retain(|a| a.depth < depth);
                self.emit(Stmt::Assign(dst, RVal::Use(Operand::Unit)));
            }
        }
        Ok(false)
    }

    /// The statements of a block, and its value: `None` when every path
    /// leaves it by `return`, `break` or `continue`.
    fn block_value(&mut self, block: Node<'a>) -> R<Option<Operand>> {
        let permissions = self
            .tracks_permissions
            .then(|| self.charter_permissions.clone());
        let entered = self.proof_enter(block)?;
        let result = self.block_value_inner(block)?;
        if result.is_some()
            && let Some(permissions) = permissions
        {
            self.check_scope_permissions(&permissions, block_end(block))?;
        }
        self.proof_leave(block, entered, result.is_none())?;
        Ok(result)
    }
    fn block_value_inner(&mut self, block: Node<'a>) -> R<Option<Operand>> {
        let stmts: Vec<Node<'a>> = block.children().filter(|c| !c.is_token()).collect();
        let tail = stmts
            .last()
            .copied()
            .filter(|s| s.kind() == K::ExprStmt && s.child(K::Semi).is_none());
        for (index, s) in stmts.iter().enumerate() {
            if tail.is_some_and(|t| t.index() == s.index()) {
                break;
            }
            let root_start = (self.blocks.len() == 1 && !self.logical_rewrites.is_empty())
                .then(|| self.blocks[0].len());
            let continuing = self.statement(*s)?;
            if let Some(start) = root_start {
                self.proof_origins
                    .push((start..self.blocks[0].len(), s.span()));
            }
            if !continuing {
                reject_unvisited_proofs(
                    self.resolved,
                    self.checked,
                    self.body,
                    self.file,
                    &stmts[index + 1..],
                )?;
                return Ok(None);
            }
        }
        let value = match tail.and_then(first_expr) {
            Some(e) => {
                let ty = self.ty_of(e)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(e)?;
                    return Ok(None);
                }
                (self.operand(e)?, Some((ty, e.span())))
            }
            None => (Operand::Unit, None),
        };
        // the block's aliases end with it, after its value is taken
        let depth = self.scopes.len();
        if !self.aliases.iter().any(|a| a.depth >= depth) {
            return Ok(Some(value.0));
        }
        let v = match value {
            (v, Some((ty, at))) => self.unalias(v, ty, depth, at)?,
            (v, None) => v,
        };
        self.release(depth, block_end(block), true)?;
        self.aliases.retain(|a| a.depth < depth);
        Ok(Some(v))
    }

    /// A statement; whether control can reach the end of it.
    fn statement(&mut self, s: Node<'a>) -> R<bool> {
        let existing = self.aliases.len();
        let continuing = self.statement_inner(s)?;
        if continuing {
            for i in (existing..self.aliases.len()).rev() {
                // A named result can keep a temporary accessor parent until block exit.
                if self.aliases[i].temporary
                    && !self.aliases[i + 1..]
                        .iter()
                        .any(|child| root(&child.place) == self.aliases[i].core)
                {
                    self.release_alias(i, s.span(), true)?;
                    self.aliases.remove(i);
                }
            }
        }
        Ok(continuing)
    }

    fn statement_inner(&mut self, s: Node<'a>) -> R<bool> {
        if self.record_deed_record_statement(s)? || self.bind_deed_field_alias(s)? {
            return Ok(true);
        }
        self.record_charter_snapshot_binding(s)?;
        if self.record_charter_statement(s)? {
            return Ok(true);
        }
        match s.kind() {
            _ if self.logical_rewrites.contains(&s.index()) => {
                if let Some(block) =
                    proof_exports::initializer(self.resolved, self.checked, self.body, self.file, s)
                {
                    let target = *self.proof_scopes.last().unwrap();
                    let values = self.proof_export_values(block)?;
                    self.proof_markers
                        .begin_exports(s.index(), target, values)
                        .map_err(|message| {
                            Box::new(crate::codes::core_rejected(s.span(), &message))
                        })?;
                    return self.proof_value(s, block, target);
                }
                let marker = self
                    .proof_markers
                    .insert(ProofEvent::Statement(s.index()), &mut self.taken)
                    .map_err(|message| Box::new(crate::codes::core_rejected(s.span(), &message)))?;
                self.emit(marker);
                Ok(true)
            }
            K::FnItem | K::UseItem => Ok(true),
            K::LetStmt => self.let_stmt(s),
            K::ExprStmt => match first_expr(s) {
                Some(e) => {
                    self.effect(e)?;
                    let ty = self.ty_of(e)?;
                    Ok(!matches!(self.tys.kind(ty), Kind::Never))
                }
                None => Ok(true),
            },
            _ => Err(ny(s.span(), "here", "this statement")),
        }
    }

    /// Delay erased permission step calls until the checked logical environment is
    /// available. The private marker preserves their position among runtime
    /// statements and is replaced before Core checking.
    fn record_charter_statement(&mut self, statement: Node<'a>) -> R<bool> {
        if self.charter_sites.is_none() || !matches!(statement.kind(), K::ExprStmt | K::LetStmt) {
            return Ok(false);
        }
        let Some(mut call) = statement
            .children()
            .filter(|n| is_expr_kind(n.kind()))
            .last()
        else {
            return Ok(false);
        };
        if statement.kind() == K::LetStmt
            && let Some(pattern) = statement.child(K::IdentPat)
            && call.kind() == K::PathExpr
        {
            let ty = self.ty_of(call)?;
            let action = if statement
                .child(K::PathType)
                .is_some_and(|path| charter::deed_path(self.resolved, self.file, path))
                || charter::deed(self.checked, ty)
            {
                Some(None)
            } else if pattern.child(K::Mut).is_none()
                && self.local_of(call).is_some()
                && let Some(name) = pattern.child(K::Ident)
                && let Kind::Adt(item, _) = self.tys.kind(ty)
                && self.checked.sigs.adts[&item].logical
                && self.checked.sigs.adts[&item].copy
            {
                Some(Some(RuntimeDeedSite::LogicalAlias(name.index())))
            } else {
                None
            };
            if let Some(action) = action {
                let marker = self.charter_site(statement, vec![], None, action);
                self.emit(Stmt::Var(marker, CTy::Unit));
                return Ok(true);
            }
        }
        if call.kind() == K::WithPerms
            && let Some(inner) = charter::direct_call(call)
        {
            call = inner;
        }
        let Some(selected) = self.body.calls.get(&call.index()) else {
            return Ok(false);
        };
        if !self.tys.names.deed_steps.contains(&selected.function.0) {
            return Ok(false);
        }
        let callee = &self.checked.sigs.fns[selected.function.0 as usize];
        let signature = &self.checked.sigs.fns[self.current.0 as usize];
        let caller_uses_deed_contract = self.tys.names.deed_steps.contains(&self.current.0);
        let declaration = self
            .resolved
            .world
            .file(signature.file)
            .parsed
            .tree
            .node(signature.node);
        if (signature.trait_owner.is_some() && !caller_uses_deed_contract)
            || signature.generics.iter().any(|p| {
                p.kind != GenericKind::Type
                    && !(caller_uses_deed_contract
                        && charter::contract_ledger_generic(
                            signature,
                            p,
                            charter::has_index_requirement(self.resolved, signature, declaration),
                        ))
            })
        {
            return Err(ny(
                statement.span(),
                "this permission step call",
                "a typed deed call in a trait default or a runtime function with logical parameters",
            ));
        }
        let mut snapshots = Vec::new();
        self.charter_snapshots(call, &mut snapshots)?;
        let runtime = if callee.permission_step {
            None
        } else {
            if !snapshots.is_empty() {
                return Err(ny(
                    statement.span(),
                    "this deed call",
                    "an inline snapshot in a runtime deed call",
                ));
            }
            let (destination, arguments) = self.runtime_deed_call(statement, call, callee)?;
            Some(RuntimeDeedSite::Call(destination, arguments))
        };
        let marker = self.charter_site(statement, snapshots, None, runtime);
        self.emit(Stmt::Var(marker, CTy::Unit));
        Ok(true)
    }

    fn tail_runtime_deed_call(&mut self, value: Node<'a>) -> R<Option<Operand>> {
        if self.charter_sites.is_none() {
            return Ok(None);
        }
        let call = match value.kind() {
            K::CallExpr | K::MethodCall => value,
            K::WithPerms => match charter::direct_call(value) {
                Some(call) => call,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Some(target) = self.body.calls.get(&call.index()) else {
            return Ok(None);
        };
        if !self.tys.names.deed_steps.contains(&target.function.0) {
            return Ok(None);
        }
        let callee = &self.checked.sigs.fns[target.function.0 as usize];
        if callee.permission_step {
            return Ok(None);
        }
        let shape = charter::runtime_result(self.resolved, self.checked, callee)?;
        if shape.count != 1 || shape.data.is_none() {
            return Ok(None);
        }
        let ty = self.ty_of(value)?;
        let mut snapshots = Vec::new();
        self.charter_snapshots(call, &mut snapshots)?;
        if !snapshots.is_empty() {
            return Err(ny(
                value.span(),
                "this deed call",
                "an inline snapshot in a runtime deed call",
            ));
        }
        let arguments = self.runtime_deed_arguments(call, callee)?;
        let place = Place::Loc(self.temp(self.runtime_deed_ty(ty, value.span())?));
        let marker = self.charter_site(
            value,
            snapshots,
            None,
            Some(RuntimeDeedSite::Call(place.clone(), arguments)),
        );
        self.emit(Stmt::Var(marker, CTy::Unit));
        Ok(Some(if self.tys.copy(ty) {
            Operand::Copy(place)
        } else {
            Operand::Move(place)
        }))
    }

    fn runtime_deed_arguments(&mut self, call: Node<'a>, callee: &FnSig) -> R<Vec<Arg>> {
        let written = call.child(K::Args).map(exprs).unwrap_or_default();
        let explicit_receiver = callee.receiver.is_some() && call.kind() != K::MethodCall;
        let ordinary_count = callee.params.len() + usize::from(explicit_receiver);
        if written.len() != ordinary_count {
            return Err(ny(
                call.span(),
                "this deed call",
                "this runtime deed argument list",
            ));
        }
        let mut written = written.into_iter();
        let mut arguments = Vec::new();
        if let Some((mode, _)) = callee.receiver {
            let receiver = if explicit_receiver {
                written.next()
            } else {
                first_expr(call)
            };
            let receiver =
                receiver.ok_or_else(|| ny(call.span(), "called here", "a missing receiver"))?;
            arguments.push(self.arg(receiver, mode)?);
        }
        for (argument, parameter) in written.zip(&callee.params) {
            if charter::runtime_parameter(self.resolved, self.checked, callee, parameter.ty) {
                if self.deed_record_type(argument).is_some() && parameter.mode == Mode::Val {
                    arguments.push(Arg::Val(self.deed_record_operand(argument)?));
                } else if parameter.mode == Mode::Shr
                    && charter::record_item(self.checked, self.tys.names, parameter.ty).is_some()
                {
                    let value = if argument.kind() == K::RefExpr {
                        first_expr(argument)
                            .ok_or_else(|| ny(argument.span(), "here", "this record borrow"))?
                    } else {
                        argument
                    };
                    let place = self.deed_record_place(value)?;
                    arguments.push(Arg::Shr(self.check_borrowed_argument(
                        value,
                        Mode::Shr,
                        place,
                    )?));
                } else {
                    arguments.push(self.arg(argument, parameter.mode)?);
                }
            }
        }
        Ok(arguments)
    }

    fn runtime_deed_call(
        &mut self,
        statement: Node<'a>,
        call: Node<'a>,
        callee: &FnSig,
    ) -> R<(Place, Vec<Arg>)> {
        let shape = charter::runtime_result(self.resolved, self.checked, callee)?;
        let arguments = self.runtime_deed_arguments(call, callee)?;
        let patterns = if let Some(tuple) = statement.child(K::TuplePat) {
            tuple
                .children()
                .filter(|child| !child.is_token())
                .collect::<Vec<_>>()
        } else {
            statement.child(K::IdentPat).into_iter().collect()
        };
        for binding in patterns
            .iter()
            .filter_map(|pattern| crate::pattern_binding(self.resolved, self.file, *pattern))
        {
            if let Some(local) = self.body.locals.get(&binding.index())
                && let Kind::Adt(item, _) = self.tys.kind(local.ty)
                && self.tys.names.deed_records.contains(&item)
                && self.checked.sigs.adts[&item].logical
            {
                self.logical_record_scopes
                    .push((self.scopes.len() - 1, binding.index()));
            }
        }
        let place = if let Some((index, _)) = shape.data {
            let Some(name) = patterns
                .get(index)
                .and_then(|pattern| pattern.child(K::Ident))
            else {
                return Err(ny(
                    statement.span(),
                    "this binding",
                    "a runtime deed result without a data binding",
                ));
            };
            if patterns.len() != shape.count {
                return Err(ny(
                    statement.span(),
                    "this binding",
                    "this runtime deed result pattern",
                ));
            }
            let ty = self
                .body
                .locals
                .get(&name.index())
                .ok_or_else(|| {
                    ny(
                        name.span(),
                        "this result",
                        "a runtime deed result without a checked type",
                    )
                })?
                .ty;
            let core = self.runtime_deed_ty(ty, name.span())?;
            let binding = self.declare(name.index(), name.text(self.text));
            self.emit(Stmt::Var(binding.clone(), core));
            self.scopes.last_mut().unwrap().push(binding.clone());
            binding
        } else {
            self.temp(CTy::Unit)
        };
        Ok((Place::Loc(place), arguments))
    }

    fn charter_site(
        &mut self,
        statement: Node<'a>,
        snapshots: Vec<CharterSnapshot>,
        snapshot_binding: Option<u32>,
        runtime: Option<RuntimeDeedSite>,
    ) -> String {
        self.charter_site_at(statement.index(), snapshots, snapshot_binding, runtime)
    }

    fn charter_site_at(
        &mut self,
        source: u32,
        snapshots: Vec<CharterSnapshot>,
        snapshot_binding: Option<u32>,
        runtime: Option<RuntimeDeedSite>,
    ) -> String {
        let sites = self.charter_sites.as_mut().expect("permission step caller");
        let name = format!("$deed call {}", sites.len());
        assert!(self.taken.insert(name.clone()));
        sites.push(CharterSite {
            marker: name.clone(),
            source,
            scopes: self.proof_scopes[1..].to_vec(),
            snapshots,
            snapshot_binding,
            runtime,
        });
        name
    }

    fn record_charter_snapshot_binding(&mut self, statement: Node<'a>) -> R<()> {
        if self.charter_sites.is_none() || statement.kind() != K::LetStmt {
            return Ok(());
        }
        let Some(binding) = statement
            .child(K::IdentPat)
            .and_then(|pat| pat.child(K::Ident))
        else {
            return Ok(());
        };
        let ledger_read = self.charter_snapshot_uses.contains(&binding.index());
        let loop_proof_read =
            !self.proof_loops.is_empty() && self.logical_rewrites.contains(&statement.index());
        if !(ledger_read || loop_proof_read)
            || !self
                .body
                .locals
                .get(&binding.index())
                .is_some_and(|local| !local.mutable)
        {
            return Ok(());
        }
        let mut initializer = first_expr(statement);
        while let Some(inner) = initializer.filter(|inner| inner.kind() == K::ParenExpr) {
            initializer = first_expr(inner);
        }
        if let Some(initializer) = initializer.filter(|e| e.kind() == K::SnapExpr) {
            let mut snapshots = Vec::new();
            self.charter_snapshots(initializer, &mut snapshots)?;
            if !snapshots.is_empty() {
                let marker = self.charter_site(statement, snapshots, Some(binding.index()), None);
                self.emit(Stmt::Var(marker, CTy::Unit));
            }
        }
        Ok(())
    }

    fn charter_snapshots(&mut self, node: Node<'a>, snapshots: &mut Vec<CharterSnapshot>) -> R<()> {
        if node.kind() == K::SnapExpr {
            let mut operand = node.children().find(|child| !child.is_token());
            while let Some(inner) = operand.filter(|inner| inner.kind() == K::ParenExpr) {
                operand = first_expr(inner);
            }
            if let Some(operand) = operand.filter(|operand| operand.kind() == K::PathExpr)
                && let Some(decl) = self.local_of(operand)
                && self.names.contains_key(&decl)
                && let Some(ty) = self
                    .body
                    .locals
                    .get(&decl)
                    .and_then(|local| self.tys.core_ty(local.ty))
                && matches!(
                    ty,
                    CTy::Bool | CTy::Unit | CTy::Int(_) | CTy::SInt(_) | CTy::TargetInt(..)
                )
                && let Place::Loc(local) = self.place(operand)?
            {
                self.check_use(&Place::Loc(local.clone()), Use::Read, operand.span())?;
                snapshots.push(CharterSnapshot {
                    source: node.index(),
                    local,
                    ty,
                });
            }
        } else {
            for child in node.children().filter(|child| !child.is_token()) {
                self.charter_snapshots(child, snapshots)?;
            }
        }
        Ok(())
    }

    fn let_stmt(&mut self, s: Node<'a>) -> R<bool> {
        let pat = s.children().find(|c| {
            matches!(
                c.kind(),
                K::IdentPat | K::WildPat | K::TuplePat | K::StructPat | K::TupleStructPat
            )
        });
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| is_expr_kind(c.kind()));
        if let Some(init) = init.filter(|e| e.kind() != K::RefExpr)
            && matches!(self.tys.kind(self.ty_of(init)?), Kind::Never)
        {
            self.effect(init)?;
            return Ok(false);
        }
        let binds = s.child(K::PermBinds);
        if let Some(binds) = binds
            && pat.is_some_and(|p| p.kind() == K::WildPat)
        {
            let Some(init) = init else {
                return Err(ny(
                    binds.span(),
                    "these results",
                    "permission bindings without an initializer",
                ));
            };
            let ty = self.core_ty(self.ty_of(init)?, init.span())?;
            if ty != CTy::Unit {
                return Err(ny(
                    init.span(),
                    "this result",
                    "discarding a data result with permission bindings",
                ));
            }
            let r = self.contract_call(init, Some(binds), None)?;
            if r != RVal::Use(Operand::Unit) {
                let dst = self.temp(ty);
                self.emit_assignment(init, Place::Loc(dst), r)?;
            }
            return Ok(true);
        }
        if let (Some(pat), Some(init)) = (pat, init)
            && pat.kind() == K::StructPat
            && binds.is_none()
        {
            return self.let_struct(pat, init).map(|()| true);
        }
        let Some(pat) = pat.filter(|p| p.kind() == K::IdentPat) else {
            return Err(ny(
                s.span(),
                "here",
                "a `let` with a pattern other than a name",
            ));
        };
        if let Some(init) = init.filter(|i| i.kind() == K::RefExpr && binds.is_none()) {
            return self.bind_alias(pat, init).map(|()| true);
        }
        let name_tok = pat
            .child(K::Ident)
            .ok_or_else(|| ny(s.span(), "here", "this `let`"))?;
        let local = self
            .body
            .locals
            .get(&name_tok.index())
            .copied()
            .ok_or_else(|| ny(s.span(), "here", "this `let`"))?;
        let ty = self.core_ty(local.ty, name_tok.span())?;
        let x = self.declare(name_tok.index(), name_tok.text(self.text));
        if matches!(ty, CTy::Perm(..)) {
            let value =
                init.ok_or_else(|| ny(s.span(), "this binding", "an uninitialized permission"))?;
            if value.kind() == K::FieldExpr && binds.is_none() {
                let from = self.place(value)?;
                return self
                    .take_permission_field(from, ty, x, value.span())
                    .map(|()| true);
            }
            return self.bind_permission_call(value, binds, x).map(|()| true);
        }
        self.emit(Stmt::Var(x.clone(), ty));
        self.scopes
            .last_mut()
            .expect("a scope is open")
            .push(x.clone());
        match init {
            Some(e) if binds.is_some() => {
                let r = self.contract_call(e, binds, None)?;
                self.emit_assignment(e, Place::Loc(x), r)?;
            }
            Some(e) => self.compute_into(e, Place::Loc(x))?,
            None => {
                if let Some(binds) = binds {
                    return Err(ny(
                        binds.span(),
                        "these results",
                        "permission bindings without an initializer",
                    ));
                }
                if local.mutable {
                    return Err(ny(s.span(), "here", "a `let mut` with no value"));
                }
                self.deferred.insert(name_tok.index(), Given::No);
                self.deferred_depth
                    .insert(name_tok.index(), self.loops.len());
            }
        };
        Ok(true)
    }

    /// An expression for what it does, its value dropped.
    fn effect(&mut self, e: Node<'a>) -> R<()> {
        match e.kind() {
            K::AbortExpr => {
                self.emit(Stmt::Abort);
                Ok(())
            }
            K::ParenExpr if exprs(e).len() == 1 => self.effect(exprs(e)[0]),
            K::AssignExpr => self.assign(e),
            K::IfExpr => self.if_expr(e, None),
            K::MatchExpr => self.match_expr(e, None),
            K::WhileExpr => self.while_expr(e),
            K::LoopExpr => self.loop_expr(e),
            K::Block | K::UsingExpr => {
                self.open();
                let block = if e.kind() == K::UsingExpr {
                    self.scoped_expression(e)?
                } else {
                    e
                };
                let v = self.block_value(block)?;
                if let Some(value) = &v {
                    self.discard_operand(e, value.clone())?;
                }
                let b = self.close(v.is_none());
                self.emit(b);
                Ok(())
            }
            K::BreakExpr | K::ContinueExpr => {
                if first_expr(e).is_some() {
                    return Err(ny(e.span(), "here", "a `break` with a value"));
                }
                let Some((label, depth)) = self.loops.last().cloned() else {
                    return Err(ny(e.span(), "here", "this `break`"));
                };
                self.settle();
                self.release(depth + 1, e.span(), false)?;
                let state = self.opened_outside(depth);
                if e.kind() == K::BreakExpr {
                    self.record_loop_exit(state, e.span())?;
                } else {
                    self.at_head(state, e.span())?;
                }
                self.end_from(depth);
                if self.typed_proofs {
                    self.proof_event(
                        ProofEvent::LoopJump {
                            node: *self.proof_loops.last().unwrap(),
                            backedge: e.kind() == K::ContinueExpr,
                        },
                        e.span(),
                    )?;
                }
                self.emit(if e.kind() == K::BreakExpr {
                    Stmt::Brk(label)
                } else {
                    Stmt::Cont(label)
                });
                Ok(())
            }
            K::ReturnExpr
                if (self.proof_root.is_some() || self.tracks_permissions)
                    && first_expr(e).is_some_and(|n| {
                        matches!(n.kind(), K::Block | K::IfExpr | K::ParenExpr)
                            || (self.tracks_permissions && n.kind() == K::MatchExpr)
                    }) =>
            {
                self.return_expr(first_expr(e).unwrap())
            }
            K::ReturnExpr => {
                if self
                    .runtime_deed_result
                    .is_some_and(|shape| shape.count > 0)
                    && let Some(value) = first_expr(e)
                {
                    return self.return_expr(value);
                }
                if self
                    .tys
                    .names
                    .ordinary_permissions
                    .get(&self.current)
                    .is_some_and(|p| p.output)
                    && let Some(value) = first_expr(e)
                {
                    return self.return_permission(value);
                }
                let (v, ty) = match first_expr(e) {
                    Some(v) => {
                        let ty = self.ty_of(v)?;
                        if matches!(self.tys.kind(ty), Kind::Never) {
                            return self.effect(v);
                        }
                        (self.operand(v)?, ty)
                    }
                    None => (Operand::Unit, self.ty_of(e)?),
                };
                self.ret(v, ty, e.span())
            }
            K::CallExpr | K::MethodCall | K::WithPerms => {
                // `assert` is a statement of its own, with no value
                let r = self.rval(e)?;
                if let RVal::Use(_) = r {
                    return Ok(());
                }
                let ty = self.ty_of(e)?;
                let core = self.core_ty(ty, e.span())?;
                let t = self.temp(core);
                let result = Place::Loc(t);
                self.emit_assignment(e, result.clone(), r)?;
                if self.tys.kind(ty) == Kind::Never {
                    self.emit(Stmt::CaseE(Operand::Move(result), vec![]));
                }
                Ok(())
            }
            _ if self.is_place(e) && self.tys.kind(self.ty_of(e)?) == Kind::Never => {
                let value = self.operand(e)?;
                self.emit(Stmt::CaseE(value, vec![]));
                Ok(())
            }
            K::ProveExpr => self.prove(e),
            K::QuantExpr | K::TakeExpr | K::WitnessExpr | K::Hole => {
                Err(ny(e.span(), "here", "logical code and permissions"))
            }
            // `operand` hands a unit or diverging expression back here: one
            // this match does not lower (a `for`, retired with ops.for) is
            // not supported, rather than passed back and forth.
            _ if {
                let ty = self.ty_of(e)?;
                matches!(self.tys.kind(ty), Kind::Never)
                    || matches!(self.core_ty(ty, e.span())?, CTy::Unit)
            } =>
            {
                Err(ny(e.span(), "here", "this expression"))
            }
            _ => {
                let o = self.operand(e)?;
                self.discard_operand(e, o)
            }
        }
    }

    fn can_discard(&mut self, ty: Ty, e: Node<'_>) -> R<bool> {
        let discard = if matches!(
            self.tys.kind(ty),
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_)
        ) {
            true
        } else if let Some(discard) = self.discard_evidence.get(&ty) {
            *discard
        } else {
            let (_, discard) = proverb_types::class_evidence_in_body(
                self.resolved,
                &self.checked.sigs,
                &View {
                    global: &self.checked.sigs.interner,
                    local: &self.body.local,
                },
                &self.checked.sigs.fns[self.current.0 as usize],
                ty,
            )
            .map_err(|_| {
                ny(
                    e.span(),
                    "this value is discarded",
                    "Discard evidence for this expression type",
                )
            })?;
            self.discard_evidence.insert(ty, discard);
            discard
        };
        Ok(discard)
    }

    fn discard_operand(&mut self, e: Node<'_>, value: Operand) -> R<()> {
        if matches!(value, Operand::Unit) {
            return Ok(());
        }
        let ty = self.ty_of(e)?;
        let discard = self.can_discard(ty, e)?;
        if !discard {
            return Err(Box::new(Diagnostic::new(crate::codes::DISCARD_REQUIRED,
                format!("`{}` cannot be discarded", e.text(self.text)), e.span(), "this expression's value is discarded")
                .note("the value's type is not known to satisfy `Discard`")
                .help("return the value, pass it to a consuming function, or require `Discard` when discarding is intended")));
        }
        // Copy leaves its source readable. Moving consumes it even when the
        // discarded value has no runtime payload. Keep that transfer in core.
        if matches!(value, Operand::Move(_)) {
            let core = self.core_ty(ty, e.span())?;
            let temp = self.temp(core);
            self.emit(Stmt::Assign(Place::Loc(temp.clone()), RVal::Use(value)));
            self.emit(Stmt::Drop(Place::Loc(temp)));
        }
        Ok(())
    }

    // ---- propositions ------------------------------------------------------

    /// The propositions of a `needs` or `gives` clause.
    fn contract(&mut self, clause: Node<'a>, out: &mut Vec<Term>) -> R<()> {
        for item in clause.children().filter(|c| c.kind() == K::ContractItem) {
            if clause.kind() == K::Needs && proverb_types::items::unit_need(item).is_some() {
                continue;
            }
            if clause.kind() == K::Gives
                && self.checked.sigs.fns[self.current.0 as usize]
                    .record_gives
                    .iter()
                    .any(|given| given.node == item.index())
            {
                continue;
            }
            if crate::permissions::permission_contract_item(
                self.resolved,
                self.file,
                clause.kind(),
                item,
            ) {
                continue;
            }
            let prop = item
                .child(K::ProofType)
                .and_then(|proof| {
                    first_expr(proof)
                        .or_else(|| proof.child(K::PathType).filter(|p| self.is_dead(*p)))
                })
                .ok_or_else(|| ny(item.span(), "here", "a permission in a contract"))?;
            self.conjuncts(prop, out)?;
        }
        Ok(())
    }

    fn is_dead(&self, node: Node<'_>) -> bool {
        let path = match node.kind() {
            K::PathType => Some(node),
            K::CallExpr => first_expr(node).filter(|target| target.kind() == K::PathExpr),
            _ => None,
        };
        path.and_then(|target| segments(target).last().copied())
            .and_then(|name| self.def(name))
            .is_some_and(|def| {
                matches!(def, Def::Item(id)
                if self.resolved.world.is_std_item(id, "lifetime", "Dead"))
            })
    }

    /// `prove(p)`, or `prove(p) by _`: the core's search stands in for the
    /// hole. A proof written out is not covered yet.
    fn prove(&mut self, e: Node<'a>) -> R<()> {
        if let Some(by) = e
            .children()
            .find(|c| !c.is_token() && c.kind() != K::ParenExpr)
            && by.kind() != K::Hole
        {
            return Err(ny(by.span(), "here", "a proof written out"));
        }
        let prop = e
            .child(K::ParenExpr)
            .ok_or_else(|| ny(e.span(), "here", "this `prove`"))?;
        let mut terms = Vec::new();
        self.conjuncts(prop, &mut terms)?;
        self.proof_event(ProofEvent::Locate(e.index()), e.span())?;
        for t in terms {
            self.emit(Stmt::Prove(t));
        }
        self.proof_event(ProofEvent::EndLocation(e.index()), e.span())?;
        Ok(())
    }

    /// A proposition, split at `&&`: the core states facts one at a time.
    fn conjuncts(&mut self, e: Node<'a>, out: &mut Vec<Term>) -> R<()> {
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.conjuncts(exprs(e)[0], out),
            K::BinExpr if self.operator(e) == "&&" => {
                for part in exprs(e) {
                    self.conjuncts(part, out)?;
                }
                Ok(())
            }
            _ => {
                out.push(self.term(e)?);
                Ok(())
            }
        }
    }

    /// A logical term: literals, names of parameters, locals and the
    /// result, arithmetic, comparisons and `!`.
    fn term(&mut self, e: Node<'a>) -> R<Term> {
        let app = |f: &str, args: Vec<Term>| {
            args.into_iter().fold(Term::Const(f.to_string()), |f, a| {
                Term::App(Box::new(f), Box::new(a))
            })
        };
        match e.kind() {
            K::ParenExpr if exprs(e).len() == 1 => self.term(exprs(e)[0]),
            K::Lit => {
                let tok = e
                    .children()
                    .next()
                    .ok_or_else(|| ny(e.span(), "here", "this literal"))?;
                match tok.kind() {
                    K::True => Ok(Term::Bool(true)),
                    K::False => Ok(Term::Bool(false)),
                    K::Char => proverb_syntax::lex::character_value(tok.text(self.text))
                        .map(|n| Term::Nat(u64::from(n)))
                        .ok_or_else(|| ny(tok.span(), "here", "this character literal")),
                    K::Int => {
                        let text: String =
                            tok.text(self.text).chars().filter(|c| *c != '_').collect();
                        let digits = text.split(['i', 'u']).next().unwrap_or(&text);
                        let (radix, digits) = if let Some(d) = digits.strip_prefix("0x") {
                            (16, d)
                        } else if let Some(d) = digits.strip_prefix("0o") {
                            (8, d)
                        } else if let Some(d) = digits.strip_prefix("0b") {
                            (2, d)
                        } else {
                            (10, digits)
                        };
                        u128::from_str_radix(digits, radix)
                            .map(|n| {
                                u64::try_from(n)
                                    .map(Term::Nat)
                                    .unwrap_or_else(|_| Term::BigNat(n.into()))
                            })
                            .map_err(|_| ny(e.span(), "here", "this logical integer literal"))
                    }
                    _ => Err(ny(e.span(), "here", "this literal in a proposition")),
                }
            }
            K::PathExpr => {
                let names = segments(e);
                match names.as_slice() {
                    [one] => match self.def(*one) {
                        Some(Def::Local(l)) if l.kind == LocalKind::Result => {
                            let source = &self.checked.sigs.fns[self.current.0 as usize];
                            Ok(self.reference_model(source.ret, Term::Var("result".into())))
                        }
                        Some(Def::Local(l)) if l.kind != LocalKind::Generic => {
                            let x = self.name_of(l.decl, e.span())?;
                            // logical code uses places as runtime code does
                            // (`values.alias.exclusive`)
                            if !self.aliases.is_empty() {
                                self.check_use(&Place::Loc(x.clone()), Use::Read, e.span())?;
                            }
                            // a proof reads the content of the whole place
                            if self.opened.get(&x).is_some_and(|m| !m.is_empty()) {
                                return Err(ny(
                                    e.span(),
                                    "here",
                                    "a proposition about a place with a field moved out",
                                ));
                            }
                            self.whole(&x, e.span())?;
                            let declaration = &self.checked.sigs.fns[self.current.0 as usize];
                            let ty = self
                                .body
                                .locals
                                .get(&l.decl)
                                .map(|local| local.ty)
                                .or_else(|| {
                                    declaration
                                        .params
                                        .iter()
                                        .find(|p| p.decl == l.decl)
                                        .map(|p| p.ty)
                                })
                                .or_else(|| {
                                    declaration
                                        .receiver
                                        .filter(|(_, deed)| *deed == l.decl)
                                        .and(declaration.self_ty)
                                });
                            let term = Term::Var(x);
                            Ok(match ty {
                                Some(ty) => self.reference_model(ty, term),
                                None => term,
                            })
                        }
                        _ => Err(ny(e.span(), "here", "this name in a proposition")),
                    },
                    _ => Err(ny(e.span(), "here", "this path in a proposition")),
                }
            }
            // a field of a local while an alias lasts: the field's place, which
            // is checked against the aliases on its own
            K::FieldExpr
                if !self.aliases.is_empty()
                    && self.is_place(e)
                    && matches!(first_expr(e).map(|b| b.kind()), Some(K::PathExpr)) =>
            {
                let p = self.place(e)?;
                self.check_use(&p, Use::Read, e.span())?;
                let Place::Field(x, f) = p else {
                    return Err(ny(e.span(), "here", "this field"));
                };
                if self.opened.get(&x).is_some_and(|m| !m.is_empty()) {
                    return Err(ny(
                        e.span(),
                        "here",
                        "a proposition about a place with a field moved out",
                    ));
                }
                self.whole(&x, e.span())?;
                Ok(app(&format!(".{f}"), vec![Term::Var(x)]))
            }
            // a field of a struct's content: its projection
            K::FieldExpr => {
                let base = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this field"))?;
                let field = e
                    .children()
                    .skip_while(|c| c.kind() != K::Dot)
                    .find(|c| c.kind() == K::Ident)
                    .ok_or_else(|| ny(e.span(), "here", "a field of a tuple in a proposition"))?;
                let base = self.term(base)?;
                Ok(app(&format!(".{}", field.text(self.text)), vec![base]))
            }
            K::MethodCall => {
                let recv = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this method"))?;
                let name = e
                    .children()
                    .skip_while(|c| c.kind() != K::Dot)
                    .find(|c| c.kind() == K::Ident)
                    .ok_or_else(|| ny(e.span(), "here", "this method"))?;
                let ty = self.ty_of(recv).ok().or_else(|| {
                    let local = self.local_of(recv)?;
                    self.body.locals.get(&local).map(|info| info.ty)
                });
                if self.is_len_call(e, name) {
                    match ty.map(|ty| self.tys.kind(ty)) {
                        Some(Kind::Array(_, Some(len))) => {
                            if let Kind::ConstLen(len) = self.tys.kind(len) {
                                self.term(recv)?;
                                return Ok(Term::Nat(len));
                            }
                        }
                        Some(Kind::Slice(_) | Kind::Str) => {
                            if let Some(token) = recv.child(K::Str)
                                && let Some(text) =
                                    proverb_syntax::lex::string_value(token.text(self.text))
                            {
                                return Ok(Term::Nat(text.len() as u64));
                            }
                            return Ok(app("len", vec![self.term(recv)?]));
                        }
                        _ => {}
                    }
                }
                Err(ny(e.span(), "here", "this method in a proposition"))
            }
            K::ModelExpr => {
                let argument = crate::logic::model_argument(e)?;
                crate::logic::model_place(self.resolved, self.file, argument)?;
                if argument.kind() != K::PathExpr
                    && crate::logic::capture_form(self.resolved, self.file, argument)
                        != Some("final")
                {
                    return Err(ny(
                        argument.span(),
                        "captured here",
                        "a projected model in an arithmetic contract",
                    ));
                }
                self.term(argument)
            }
            // `final(x)`: what the `&mut` parameter `x` holds at the end
            K::FinalExpr | K::CallExpr
                if crate::logic::capture_form(self.resolved, self.file, e) == Some("final") =>
            {
                let arg = crate::logic::final_operand(e)?;
                let decl = self.local_of(arg).ok_or_else(|| {
                    ny(
                        arg.span(),
                        "here",
                        "`final` of a place that is not a parameter",
                    )
                })?;
                let x = self.name_of(decl, arg.span())?;
                if !self.borrowed.contains(&x) {
                    return Err(ny(
                        arg.span(),
                        "here",
                        "`final` of a place that is not a `&mut` parameter",
                    ));
                }
                Ok(Term::Var(format!("final {x}")))
            }
            K::PathType | K::CallExpr if self.is_dead(e) => {
                let arguments = e
                    .child(K::Args)
                    .or_else(|| e.child(K::ValueArgs))
                    .map(exprs)
                    .unwrap_or_default();
                let [key] = arguments.as_slice() else {
                    return Err(ny(e.span(), "here", "Dead without one lifetime key"));
                };
                let parameter = segments(*key)
                    .last()
                    .and_then(|name| self.def(*name))
                    .and_then(|def| match def {
                        Def::Local(local) if key.kind() == K::PathExpr => {
                            self.tys.parameters.iter().find(|parameter| {
                                parameter.decl == local.decl
                                    && parameter.opaque_index.is_some_and(|ty| {
                                        self.resolved.world.is_std_item(ty, "lifetime", "Lifetime")
                                    })
                            })
                        }
                        _ => None,
                    })
                    .ok_or_else(|| ny(key.span(), "here", "Dead without a Lifetime parameter"))?;
                Ok(proverb_core::intrinsics::dead_lifetime(Term::Var(
                    parameter.name.clone(),
                )))
            }
            K::PrefixExpr if self.operator(e) == "!" => {
                let inner = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this `!`"))?;
                Ok(app("not", vec![self.term(inner)?]))
            }
            K::BinExpr => {
                let parts = exprs(e);
                let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
                    return Err(ny(e.span(), "here", "this operation"));
                };
                let op = self.operator(e);
                let (a, b) = (self.term(l)?, self.term(r)?);
                Ok(match op.as_str() {
                    "+" => app("add", vec![a, b]),
                    "-" => app("sub", vec![a, b]),
                    "*" => app("mul", vec![a, b]),
                    "/" => app("div", vec![a, b]),
                    "==" | "===" => app("eq", vec![a, b]),
                    "!=" => app("ne", vec![a, b]),
                    "<" => app("lt", vec![a, b]),
                    ">" => app("lt", vec![b, a]),
                    "<=" => app("not", vec![app("lt", vec![b, a])]),
                    ">=" => app("not", vec![app("lt", vec![a, b])]),
                    _ => {
                        return Err(ny(e.span(), "here", "this operation in a proposition"));
                    }
                })
            }
            _ => Err(ny(e.span(), "here", "this part of a proposition")),
        }
    }

    fn reference_model(&self, mut ty: Ty, mut term: Term) -> Term {
        while let Kind::Adt(item, arguments) = self.tys.kind(ty)
            && self.resolved.world.is_std_item(item, "lifetime", "Ref")
            && let [_, referent] = self.tys.list(arguments).as_slice()
        {
            term = proverb_core::intrinsics::shared_referent(term);
            ty = *referent;
        }
        term
    }

    fn assign(&mut self, e: Node<'a>) -> R<()> {
        let parts = exprs(e);
        let (Some(l), Some(r)) = (parts.first().copied(), parts.get(1).copied()) else {
            return Err(ny(e.span(), "here", "this assignment"));
        };
        if l.kind() == K::FieldExpr {
            return self.assign_field(e, l, r);
        }
        if l.kind() == K::IndexExpr {
            return self.assign_element(e, l, r);
        }
        let (decl, x) = if l.kind() == K::PathExpr {
            let decl = self
                .local_of(l)
                .ok_or_else(|| ny(l.span(), "here", "an assignment to anything but a local"))?;
            (Some(decl), self.name_of(decl, l.span())?)
        } else if self
            .reference_accessor(l)
            .is_some_and(|(_, mode)| mode == proverb_core::Mode::Mut)
        {
            let Place::Loc(alias) = self.place(l)? else {
                unreachable!()
            };
            (None, alias)
        } else {
            return Err(ny(
                l.span(),
                "here",
                "an assignment to anything but a local or a field of one",
            ));
        };
        if !self.aliases.is_empty() {
            self.check_use(&Place::Loc(x.clone()), Use::Change, l.span())?;
        }
        let op = self.operator(e);
        let lty = self.ty_of(l)?;
        let core = self.core_ty(lty, l.span())?;
        if op != "=" && !matches!(self.tys.kind(lty), Kind::Int(_) | Kind::Bool) {
            return Err(ny(
                e.span(),
                "here",
                "a compound operator on a type other than an integer or `bool`",
            ));
        }
        // the new value, computed before the old one is let go
        let mut value = if op == "=" {
            self.operand(r)?
        } else {
            let base = op.trim_end_matches('=');
            let name = match base {
                "+" => "add",
                "-" => "sub",
                "*" => "mul",
                "/" => "div",
                "%" => "mod",
                "<<" => "shl32",
                ">>" => "shr32",
                "&" => "band",
                "|" => "bor",
                "^" => "bxor",
                _ => return Err(ny(e.span(), "here", &format!("the operator `{op}`"))),
            };
            let a = Operand::Copy(Place::Loc(x.clone()));
            let a = if operand_effects(r) {
                self.snapshot_scalar(a, core.clone())
            } else {
                a
            };
            let b = self.operand(r)?;
            let t = self.temp(core.clone());
            self.emit(Stmt::Assign(
                Place::Loc(t.clone()),
                RVal::Prim(self.primitive_name(name, lty), a, b),
            ));
            Operand::Move(Place::Loc(t))
        };
        // a local declared with no value is given one once (`values.local`)
        if let Some((decl, state)) =
            decl.and_then(|decl| self.deferred.get(&decl).copied().map(|state| (decl, state)))
        {
            let in_loop = self
                .deferred_depth
                .get(&decl)
                .is_some_and(|d| *d < self.loops.len());
            let first = match state {
                Given::Yes(s) | Given::Some(s) => Some(s),
                Given::No => None,
            };
            if first.is_some() || in_loop {
                return Err(Box::new(crate::codes::assigned_twice(
                    &x,
                    e.span(),
                    first,
                    in_loop,
                )));
            }
            self.deferred.insert(decl, Given::Yes(e.span()));
        } else if self
            .opened
            .get(&x)
            .is_some_and(|m| m.len() == 1 && m.contains_key(WHOLE))
        {
            // A mutable parameter or alias moved out as a whole is restored.
            self.opened.remove(&x);
        } else {
            // the old value is dropped, a use of the place as a whole
            self.whole(&x, l.span())?;
            // the core assigns only to a moved-out place: the old value goes
            // first
            let plain = self.tys.plain(lty);
            let borrowed = self.borrowed.contains(&x) || self.alias_of(&x).is_some();
            let abstract_drop = borrowed && !plain && self.can_discard(lty, l)?;
            if borrowed && !plain && !abstract_drop {
                return Err(ny(
                    e.span(),
                    "here",
                    "an assignment that drops a value that is not plain",
                ));
            }
            // what a parameter or an alias holds is not ended, only replaced
            if borrowed || (plain && self.tys.copy(lty)) {
                // The RHS must be read before moving out its old source. This
                // also repairs ordinary Copy self-assignment (x = x).
                if matches!(&value, Operand::Copy(place) if place.root() == x) {
                    let saved = self.temp(core.clone());
                    self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(value)));
                    value = Operand::Move(Place::Loc(saved));
                }
                let d = self.temp(core);
                self.emit(Stmt::Assign(
                    Place::Loc(d.clone()),
                    RVal::Use(Operand::Move(Place::Loc(x.clone()))),
                ));
                if abstract_drop {
                    self.emit(Stmt::Drop(Place::Loc(d)));
                }
            } else {
                // The RHS may consume the old binding, including in x = x.
                // Cleanup drops a remaining Discard value. Core rejects End
                // if this binding still owns a linear value at this point.
                let tmp = self.temp(core.clone());
                self.emit(Stmt::Assign(Place::Loc(tmp.clone()), RVal::Use(value)));
                self.emit(Stmt::End(x.clone()));
                self.emit(Stmt::Var(x.clone(), core));
                self.emit(Stmt::Assign(
                    Place::Loc(x),
                    RVal::Use(Operand::Move(Place::Loc(tmp))),
                ));
                return Ok(());
            }
        }
        self.emit(Stmt::Assign(Place::Loc(x), RVal::Use(value)));
        Ok(())
    }

    /// Replace the element selected before evaluating the new value (elab.element).
    fn assign_element(&mut self, e: Node<'a>, left: Node<'a>, right: Node<'a>) -> R<()> {
        let ty = self.ty_of(left)?;
        if self.operator(e) != "=" || !self.tys.plain(ty) {
            return Err(ny(
                e.span(),
                "here",
                "a compound or non-plain indexed assignment",
            ));
        }
        let core = self.core_ty(ty, left.span())?;
        let place = self.place(left)?;
        if !matches!(place, Place::Elem(..)) {
            return Err(ny(left.span(), "here", "assigning to a whole slice"));
        }
        self.check_use(&place, Use::Change, left.span())?;
        let value = self.operand(right)?;
        let saved = self.temp(core.clone());
        self.emit(Stmt::Assign(Place::Loc(saved.clone()), RVal::Use(value)));
        // Replace the content through a hold. Core never assigns to the
        // element projection itself.
        let alias = self.fresh_name();
        self.emit(Stmt::Hold(alias.clone(), proverb_core::Mode::Mut, place));
        let old = self.temp(core);
        self.emit(Stmt::Assign(
            Place::Loc(old),
            RVal::Use(Operand::Move(Place::Loc(alias.clone()))),
        ));
        self.emit(Stmt::Assign(
            Place::Loc(alias.clone()),
            RVal::Use(Operand::Move(Place::Loc(saved))),
        ));
        self.emit(Stmt::Release(alias));
        Ok(())
    }

    /// `let S { f, g: y, .. } = e;`: open the value and move or copy each
    /// named field into a local (`values.open.move`).
    fn let_struct(&mut self, pat: Node<'a>, init: Node<'a>) -> R<()> {
        if self.is_place(init) && !self.aliases.is_empty() {
            let p = self.place(init)?;
            if self.alias_of(root(&p)).is_some() {
                return Err(ny(
                    init.span(),
                    "here",
                    "taking a place apart through an alias",
                ));
            }
        }
        let ty = self.ty_of(init)?;
        if let Kind::Adt(item, _) = self.tys.kind(ty) {
            let adt = &self.checked.sigs.adts[&item];
            if let Some(field) = adt.fields.iter().find(|field| {
                matches!(
                    self.checked.sigs.interner.global_kind(field.ty),
                    Kind::Std(proverb_types::Std::Alive, _)
                ) && !pat
                    .children()
                    .filter(|node| node.kind() == K::FieldPat)
                    .filter_map(|node| node.child(K::Ident))
                    .any(|name| name.text(self.text) == field.name)
            }) {
                return Err(Box::new(
                    Diagnostic::new(
                        crate::codes::DISCARD_REQUIRED,
                        format!(
                            "this pattern leaves the permission in `{}` unused",
                            field.name
                        ),
                        pat.span(),
                        "the field holds a linear permission",
                    )
                    .help("bind the permission field and transfer or consume it"),
                ));
            }
        }
        let core = self.core_ty(ty, init.span())?;
        let value = self.operand(init)?;
        let x = self.temp(core);
        self.emit(Stmt::Assign(Place::Loc(x.clone()), RVal::Use(value)));
        self.emit(Stmt::Destruct(x.clone()));
        for fp in pat.children().filter(|c| c.kind() == K::FieldPat) {
            let field = fp
                .child(K::Ident)
                .ok_or_else(|| ny(fp.span(), "here", "this field pattern"))?;
            // `f`, or `f: y`
            let name_tok = match fp.child(K::IdentPat) {
                Some(p) if p.children().count() == 1 => {
                    crate::pattern_binding(self.resolved, self.file, p)
                        .ok_or_else(|| ny(p.span(), "here", "a refutable field pattern"))?
                }
                Some(_) => return Err(ny(fp.span(), "here", "a nested pattern")),
                None if fp.children().any(|c| !c.is_token()) => {
                    return Err(ny(fp.span(), "here", "a nested pattern"));
                }
                None => field,
            };
            let local = self
                .body
                .locals
                .get(&name_tok.index())
                .copied()
                .ok_or_else(|| ny(fp.span(), "here", "this field pattern"))?;
            let ty = self.core_ty(local.ty, name_tok.span())?;
            let y = self.declare(name_tok.index(), name_tok.text(self.text));
            let f = field.text(self.text).to_string();
            let from = Place::Field(x.clone(), f.clone());
            if matches!(ty, CTy::Perm(..)) {
                self.emit(Stmt::Take(y.clone(), from));
                self.record_permission(y, ty);
                continue;
            }
            self.emit(Stmt::Var(y.clone(), ty));
            self.scopes
                .last_mut()
                .expect("a scope is open")
                .push(y.clone());
            let o = if self.tys.copy(local.ty) {
                Operand::Copy(from)
            } else {
                if let Some(moved) = self.opened.get_mut(&x) {
                    moved.insert(f, fp.span());
                }
                Operand::Move(from)
            };
            self.emit(Stmt::Assign(Place::Loc(y), RVal::Use(o)));
        }
        Ok(())
    }

    /// `p.f = e;` and `p.f += e;`: the new value computed first, then the
    /// place opened, the old value let go if the field holds one
    /// (`values.open.assign`), and the field given the new one. The place is
    /// closed where it is next used as a whole, or where paths meet.
    fn assign_field(&mut self, e: Node<'a>, l: Node<'a>, r: Node<'a>) -> R<()> {
        let place = self.place(l)?;
        self.check_use(&place, Use::Change, l.span())?;
        if !self.aliases.is_empty()
            && let Some(from) = self.opened.get(root(&place)).and_then(|m| m.get(WHOLE))
        {
            let x = self.source_name(root(&place));
            return Err(Box::new(crate::codes::used_moved(&x, l.span(), *from)));
        }
        let Place::Field(x, f) = place.clone() else {
            return Err(ny(l.span(), "here", "this assignment"));
        };
        let op = self.operator(e);
        let lty = self.ty_of(l)?;
        let core = self.core_ty(lty, l.span())?;
        if matches!(core, CTy::Perm(..)) {
            if op != "=" {
                return Err(ny(
                    e.span(),
                    "this operator",
                    "a compound assignment to a permission field",
                ));
            }
            return self.replace_permission_field(place, r, &core, l.span());
        }
        if op != "=" && !matches!(self.tys.kind(lty), Kind::Int(_) | Kind::Bool) {
            return Err(ny(
                e.span(),
                "here",
                "a compound operator on a type other than an integer or `bool`",
            ));
        }
        let value = if op == "=" {
            self.operand(r)?
        } else {
            let name = match op.trim_end_matches('=') {
                "+" => "add",
                "-" => "sub",
                "*" => "mul",
                "/" => "div",
                "%" => "mod",
                "<<" => "shl32",
                ">>" => "shr32",
                "&" => "band",
                "|" => "bor",
                "^" => "bxor",
                _ => return Err(ny(e.span(), "here", &format!("the operator `{op}`"))),
            };
            let a = Operand::Copy(place.clone());
            let a = if operand_effects(r) {
                self.snapshot_scalar(a, core.clone())
            } else {
                a
            };
            let b = self.operand(r)?;
            let t = self.temp(core.clone());
            self.emit(Stmt::Assign(
                Place::Loc(t.clone()),
                RVal::Prim(self.primitive_name(name, lty), a, b),
            ));
            Operand::Move(Place::Loc(t))
        };
        self.open_place(&x);
        let moved_out = self
            .opened
            .get_mut(&x)
            .and_then(|moved| moved.remove(&f))
            .is_some();
        if !moved_out {
            if !self.tys.plain(lty) {
                return Err(ny(
                    e.span(),
                    "here",
                    "an assignment that drops a value that is not plain",
                ));
            }
            let d = self.temp(core);
            self.emit(Stmt::Assign(
                Place::Loc(d),
                RVal::Use(Operand::Move(place.clone())),
            ));
        }
        self.emit(Stmt::Assign(place, RVal::Use(value)));
        Ok(())
    }

    /// `if`, its value put in `dst` if it has one.
    fn if_expr(&mut self, e: Node<'a>, dst: Option<Place>) -> R<()> {
        let (cond, then, els) = e
            .conditional_parts()
            .ok_or_else(|| ny(e.span(), "here", "this `if`"))?;
        let c = self.operand(cond)?;
        // a local given its first value in a branch has one after the `if`
        // only if every branch gives it one
        let before = self.deferred.clone();
        self.settle();
        let opened = self.opened.clone();
        let permissions = self
            .tracks_permissions
            .then(|| self.charter_permissions.clone());
        let (a, a_ended) = self.branch(then, dst.clone())?;
        let permissions_a = if let Some(permissions) = &permissions {
            if !a_ended {
                self.check_scope_permissions(permissions, then.span())?;
            }
            Some(std::mem::replace(
                &mut self.charter_permissions,
                permissions.clone(),
            ))
        } else {
            None
        };
        let after_a = std::mem::replace(&mut self.deferred, before.clone());
        let open_a = std::mem::replace(&mut self.opened, opened.clone());
        let (b, b_ended) = match els {
            Some(b) => self.branch(b, dst)?,
            None => (Stmt::Block(Vec::new()), false),
        };
        if let (Some(permissions), Some(permissions_a)) = (permissions, permissions_a) {
            if !b_ended && let Some(els) = els {
                self.check_scope_permissions(&permissions, els.span())?;
            }
            self.join_permissions(permissions_a, a_ended, b_ended, e.span())?;
        }
        let after_b = std::mem::replace(&mut self.deferred, before.clone());
        let open_b = std::mem::replace(&mut self.opened, opened.clone());
        let reaching: Vec<HashMap<u32, Given>> = [(after_a, a_ended), (after_b, b_ended)]
            .into_iter()
            .filter(|(_, ended)| !ended)
            .map(|(s, _)| s)
            .collect();
        self.deferred = meet(reaching).unwrap_or(before);
        let open_reaching: Vec<Opened> = [(open_a, a_ended), (open_b, b_ended)]
            .into_iter()
            .filter(|(_, ended)| !ended)
            .map(|(s, _)| s)
            .collect();
        self.opened = self.agree(last_deed(e), open_reaching)?.unwrap_or(opened);
        self.emit_conditional(c, a, b, !a_ended || !b_ended, e.span())?;
        Ok(())
    }

    /// A branch of an `if` or an arm of a `match`, as a block of its own.
    /// The block, and whether control leaves it some other way than its end.
    fn branch(&mut self, e: Node<'a>, dst: Option<Place>) -> R<(Stmt, bool)> {
        self.open();
        let ended = match dst {
            Some(dst) => {
                let ty = self.ty_of(e)?;
                if matches!(self.tys.kind(ty), Kind::Never) {
                    self.effect(e)?;
                    true
                } else {
                    self.compute_into(e, dst)?;
                    false
                }
            }
            None => {
                if e.kind() == K::Block {
                    match self.block_value(e)? {
                        Some(value) => {
                            self.discard_operand(e, value)?;
                            false
                        }
                        None => true,
                    }
                } else {
                    self.effect(e)?;
                    let ty = self.ty_of(e)?;
                    matches!(self.tys.kind(ty), Kind::Never)
                }
            }
        };
        Ok((self.end_branch(ended), ended))
    }

    /// The end of a branch: if control reaches it, the places closed that
    /// can be, then the branch's locals ended.
    fn end_branch(&mut self, ended: bool) -> Stmt {
        if !ended {
            self.settle();
        }
        self.close(ended)
    }

    /// `match` on an enum, by value.
    fn match_expr(&mut self, e: Node<'a>, dst: Option<Place>) -> R<()> {
        self.match_body(e, dst, false)
    }
    fn match_body(&mut self, e: Node<'a>, dst: Option<Place>, returning: bool) -> R<()> {
        let scrut = first_expr(e).ok_or_else(|| ny(e.span(), "here", "this `match`"))?;
        let subject = if scrut.kind() == K::RefExpr {
            first_expr(scrut)
                .ok_or_else(|| ny(scrut.span(), "here", "this borrowed match place"))?
        } else {
            scrut
        };
        if self.typed_proofs
            && e.child(K::MatchArm).is_none()
            && scrut.kind() != K::RefExpr
            && self
                .ty_of(subject)
                .is_ok_and(|ty| matches!(self.tys.kind(ty), Kind::Unknown | Kind::Proof))
        {
            self.proof_event(ProofEvent::Statement(e.index()), e.span())?;
            self.emit(Stmt::EliminateFalse);
            return Ok(());
        }
        let sty = self.ty_of(subject)?;
        if self.tys.kind(sty) == Kind::Never && e.child(K::MatchArm).is_none() {
            if scrut.kind() == K::RefExpr {
                let mode = if scrut.child(K::Mut).is_some() {
                    Mode::Mut
                } else {
                    Mode::Shr
                };
                let place = self.borrowed_argument_place(subject, mode)?;
                self.emit(Stmt::CasePlace(
                    proverb_core::CaseAccess::Borrow(if mode == Mode::Mut {
                        proverb_core::Mode::Mut
                    } else {
                        proverb_core::Mode::Shr
                    }),
                    place,
                    vec![],
                ));
                return Ok(());
            }
            return self.effect(subject);
        }
        if scrut.kind() == K::RefExpr
            && self.irrefutable_borrow_arm(e, scrut, dst.clone(), returning)?
        {
            return Ok(());
        }
        if self.tys.kind(sty) == Kind::Bool {
            return self.bool_match(e, scrut, dst, returning);
        }
        if matches!(self.tys.kind(sty), Kind::Int(_) | Kind::Char) {
            return self.scalar_match(e, scrut, sty, dst, returning);
        }
        let Kind::Adt(id, arguments) = self.tys.kind(sty) else {
            return Err(ny(
                scrut.span(),
                "here",
                "a `match` on a value other than an enum",
            ));
        };
        let arms = || e.children().filter(|arm| arm.kind() == K::MatchArm);
        let place = self.is_place(scrut);
        if scrut.kind() == K::RefExpr || (place && arms().all(match_enum::tag_arm)) {
            let mode = if scrut.kind() == K::RefExpr && scrut.child(K::Mut).is_some() {
                Mode::Mut
            } else {
                Mode::Shr
            };
            let place = self.borrowed_argument_place(subject, mode)?;
            let source = if scrut.kind() == K::RefExpr
                && arms().any(|arm| self.nested_tag_arm(arm))
                && arms().all(|arm| self.nonbinding_arm(arm))
            {
                // Tag inspection releases its temporary projections before
                // user code. Core must still check an explicit exclusive borrow.
                if mode == Mode::Mut {
                    let hold = self.fresh_name();
                    self.emit(Stmt::Hold(hold.clone(), proverb_core::Mode::Mut, place));
                    match_enum::Subject::InspectTags {
                        place: Place::Loc(hold.clone()),
                        holds: vec![hold],
                    }
                } else {
                    match_enum::Subject::InspectTags {
                        place,
                        holds: vec![],
                    }
                }
            } else {
                match_enum::Subject::Borrow(mode, place)
            };
            return self.ordered_enum_match(e, source, (id, arguments), dst, returning);
        }
        let nested = arms().any(|arm| self.nested_tag_arm(arm));
        if nested && place && !self.tys.copy(sty) {
            let fieldless = arms().any(match_enum::names_fieldless_variant);
            let inspect = !fieldless && arms().all(|arm| self.nonbinding_arm(arm));
            if !inspect && (fieldless || arms().any(|arm| arm.child(K::If).is_some())) {
                return Err(ny(
                    scrut.span(),
                    "here",
                    "inspecting nested constructors in a non-Copy place with guarded or fieldless arms",
                ));
            }
            let place = self.borrowed_argument_place(scrut, Mode::Shr)?;
            let subject = if inspect {
                match_enum::Subject::InspectTags {
                    place,
                    holds: vec![],
                }
            } else {
                match_enum::Subject::MoveBound(place, Some((sty, scrut.span())))
            };
            return self.ordered_enum_match(e, subject, (id, arguments), dst, returning);
        }
        if place && !self.tys.copy(sty) && arms().any(|arm| arm.child(K::If).is_some()) {
            let parent = self.borrowed_argument_place(scrut, Mode::Shr)?;
            if arms().all(|arm| arm.child(K::If).is_none() || self.nonbinding_arm(arm)) {
                return self.ordered_enum_match(
                    e,
                    match_enum::Subject::MoveBound(parent, Some((sty, scrut.span()))),
                    (id, arguments),
                    dst,
                    returning,
                );
            }
            return self.guarded_place_match(e, parent, sty, (id, arguments), dst, returning);
        }
        if nested || arms().any(|arm| arm.child(K::If).is_some()) {
            let value = self.operand(scrut)?;
            return self.ordered_enum_match(
                e,
                match_enum::Subject::Value(value),
                (id, arguments),
                dst,
                returning,
            );
        }
        if place
            && !self.tys.copy(sty)
            && arms().any(match_enum::tag_arm)
            && !arms().any(match_enum::names_fieldless_variant)
        {
            let place = self.borrowed_argument_place(scrut, Mode::Shr)?;
            return self.ordered_enum_match(
                e,
                match_enum::Subject::MoveBound(place, Some((sty, scrut.span()))),
                (id, arguments),
                dst,
                returning,
            );
        }
        let adt = &self.checked.sigs.adts[&id];
        let o = self.operand(scrut)?;
        let mut names_by_variant = Vec::new();
        let mut arms: Vec<Arm> = Vec::new();
        let mut rest: Option<Node<'a>> = None;
        let before = self.deferred.clone();
        let mut after: Vec<HashMap<u32, Given>> = Vec::new();
        self.settle();
        let opened = self.opened.clone();
        let mut open_after: Vec<Opened> = Vec::new();
        let mut permissions = self.permission_arms();
        for arm in e.children().filter(|c| c.kind() == K::MatchArm) {
            // An earlier unguarded wildcard wins for every remaining variant.
            if rest.is_some() {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
                continue;
            }
            if arm.child(K::If).is_some() {
                return Err(ny(arm.span(), "here", "an arm with a guard"));
            }
            let pat = arm
                .children()
                .find(|c| !c.is_token() && !is_expr_kind(c.kind()))
                .ok_or_else(|| ny(arm.span(), "here", "this arm"))?;
            let body = arm
                .children()
                .filter(|c| is_expr_kind(c.kind()))
                .last()
                .ok_or_else(|| ny(arm.span(), "here", "this arm"))?;
            if pat.kind() == K::WildPat {
                if arm.child(K::Ident).is_some() {
                    return Err(ny(pat.span(), "here", "a named proof on a wildcard arm"));
                }
                rest = Some(body);
                continue;
            }
            let names: Vec<Node<'a>> = pat
                .children()
                .take_while(|c| c.kind() != K::LParen)
                .filter(|c| c.kind() == K::Ident)
                .collect();
            let Some(Def::Variant(_, v)) = names.last().and_then(|n| self.def(*n)) else {
                return Err(ny(
                    pat.span(),
                    "here",
                    "an arm with a pattern other than a variant",
                ));
            };
            let variant = adt.variants[v as usize].name.clone();
            if arms.iter().any(|prior| prior.variant == variant) {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
                continue;
            }
            if let Some(proof) = arm.child(K::Ident) {
                names_by_variant.push((variant.clone(), proof.index()));
            }
            self.open();
            let mut binds = Vec::new();
            for sub in pat.children().filter(|c| {
                matches!(
                    c.kind(),
                    K::IdentPat
                        | K::WildPat
                        | K::TuplePat
                        | K::TupleStructPat
                        | K::LitPat
                        | K::StructPat
                )
            }) {
                match sub.kind() {
                    K::IdentPat => {
                        let tok = crate::pattern_binding(self.resolved, self.file, sub)
                            .ok_or_else(|| {
                                ny(
                                    sub.span(),
                                    "here",
                                    "a nested constant or constructor pattern",
                                )
                            })?;
                        let x = self.declare(tok.index(), tok.text(self.text));
                        self.scopes.last_mut().expect("open").push(x.clone());
                        binds.push(x);
                    }
                    K::WildPat => {
                        let x = format!("_w{}", self.next);
                        self.next += 1;
                        self.taken.insert(x.clone());
                        self.scopes.last_mut().expect("open").push(x.clone());
                        binds.push(x);
                    }
                    _ => return Err(ny(sub.span(), "here", "a nested pattern")),
                }
            }
            let ended = if returning {
                self.return_expr(body)?;
                true
            } else {
                self.arm_body(body, dst.clone())?
            };
            let stmt = self.end_branch(ended);
            let state = std::mem::replace(&mut self.deferred, before.clone());
            let open = std::mem::replace(&mut self.opened, opened.clone());
            if let Some(permissions) = &mut permissions {
                permissions.record(self, ended, body.span())?;
            }
            if !ended {
                after.push(state);
                open_after.push(open);
            }
            arms.push(Arm {
                variant,
                binds,
                body: stmt,
            });
        }
        // `_` stands for every variant no arm names
        if let Some(body) = rest {
            let named: Vec<String> = arms.iter().map(|a| a.variant.clone()).collect();
            for v in adt.variants.iter().filter(|v| !named.contains(&v.name)) {
                self.open();
                let mut binds = Vec::new();
                for _ in &v.payload {
                    let x = format!("_w{}", self.next);
                    self.next += 1;
                    self.taken.insert(x.clone());
                    self.scopes.last_mut().expect("open").push(x.clone());
                    binds.push(x);
                }
                let ended = if returning {
                    self.return_expr(body)?;
                    true
                } else {
                    self.arm_body(body, dst.clone())?
                };
                let stmt = self.end_branch(ended);
                let state = std::mem::replace(&mut self.deferred, before.clone());
                let open = std::mem::replace(&mut self.opened, opened.clone());
                if let Some(permissions) = &mut permissions {
                    permissions.record(self, ended, body.span())?;
                }
                if !ended {
                    after.push(state);
                    open_after.push(open);
                }
                arms.push(Arm {
                    variant: v.name.clone(),
                    binds,
                    body: stmt,
                });
            }
        }
        let continuing = !after.is_empty();
        self.deferred = meet(after).unwrap_or(before);
        self.opened = self.agree(last_deed(e), open_after)?.unwrap_or(opened);
        if let Some(permissions) = permissions {
            permissions.finish(self);
        }
        // in the order the enum declares its variants
        arms.sort_by_key(|a| adt.variants.iter().position(|v| v.name == a.variant));
        self.emit_enum_match(
            e,
            |arms| Stmt::CaseE(o, arms),
            arms,
            (!names_by_variant.is_empty()).then_some(PatternNames::Cases(names_by_variant)),
            continuing,
        )
    }

    fn emit_enum_match(
        &mut self,
        e: Node<'a>,
        make_case: impl FnOnce(Vec<Arm>) -> Stmt,
        mut arms: Vec<Arm>,
        names: Option<PatternNames>,
        continuing: bool,
    ) -> R<()> {
        if self.typed_proofs {
            let branch = self
                .proof_markers
                .branch_id()
                .map_err(|m| Box::new(crate::codes::core_rejected(e.span(), &m)))?;
            self.proof_event(ProofEvent::Fork(branch), e.span())?;
            for arm in &mut arms {
                let marker = self
                    .proof_markers
                    .insert(
                        ProofEvent::EnumArm(branch, arm.variant.clone()),
                        &mut self.taken,
                    )
                    .map_err(|m| Box::new(crate::codes::core_rejected(e.span(), &m)))?;
                arm.body = Stmt::Block(vec![marker, std::mem::replace(&mut arm.body, Stmt::Skip)]);
            }
            if let Some(names) = names {
                self.proof_event(ProofEvent::MatchNames(names), e.span())?;
            }
            self.emit(make_case(arms));
            if continuing {
                self.proof_event(ProofEvent::Join(branch), e.span())?;
            }
        } else {
            self.emit(make_case(arms));
        }
        Ok(())
    }

    fn arm_body(&mut self, body: Node<'a>, dst: Option<Place>) -> R<bool> {
        let ty = self.ty_of(body)?;
        if matches!(self.tys.kind(ty), Kind::Never) {
            self.effect(body)?;
            return Ok(true);
        }
        match dst {
            Some(dst) => self.compute_into(body, dst)?,
            None => self.effect(body)?,
        }
        Ok(false)
    }

    /// A loop's label. The places closed that can be: the open places at
    /// the loop's head are those of each `continue`.
    fn label(&mut self, source: u32) -> String {
        let l = format!("L{}", self.loops.len());
        self.settle();
        self.flows.push(LoopFlow {
            opened_at_head: self.opened.clone(),
            permissions_at_head: self.charter_permissions.clone(),
            ..LoopFlow::default()
        });
        self.loops.push((l.clone(), self.scopes.len()));
        if self.typed_proofs {
            self.proof_loops.push(source);
        }
        l
    }

    /// A jump back to the head of the innermost loop: the open places are
    /// those at the head (`values.open.join`).
    fn at_head(&self, state: Opened, at: Span) -> R<()> {
        let flow = self.flows.last().expect("a loop is open");
        if self.tracks_permissions {
            self.check_permissions_agree(
                &flow.permissions_at_head,
                at,
                "the next iteration must start with the same permissions as this one",
            )?;
        }
        self.agree_at(at, vec![flow.opened_at_head.clone(), state], true)
            .map(|_| ())
    }

    fn record_loop_exit(&mut self, state: Opened, at: Span) -> R<()> {
        if self.tracks_permissions {
            let flow = self.flows.last().expect("a loop is open");
            self.check_scope_permissions(&flow.permissions_at_head, at)?;
            if let Some(permissions) = &flow.permissions_at_exit {
                self.check_permissions_agree(
                    permissions,
                    at,
                    "every exit from the loop must leave the same permissions available",
                )?;
            } else {
                self.flows.last_mut().unwrap().permissions_at_exit =
                    Some(self.charter_permissions.clone());
            }
        }
        self.flows
            .last_mut()
            .expect("a loop is open")
            .opened_at_exits
            .push(state);
        Ok(())
    }

    /// The end of a loop: the open places after it are those at each way
    /// out of it.
    fn end_loop(&mut self, at: Span) -> R<()> {
        self.loops.pop();
        if self.typed_proofs {
            self.proof_loops.pop();
        }
        let flow = self.flows.pop().expect("a loop is open");
        self.opened = self
            .agree(last_deed_of(at), flow.opened_at_exits)?
            .unwrap_or(flow.opened_at_head);
        if self.tracks_permissions {
            self.charter_permissions = flow.permissions_at_exit.unwrap_or(flow.permissions_at_head);
        }
        Ok(())
    }

    /// Before the implicit `continue` at the end of a loop's body.
    fn loop_back(&mut self, at: Span) -> R<()> {
        self.settle();
        let depth = self.loops.last().map_or(0, |(_, d)| *d);
        let state = self.opened_outside(depth);
        self.at_head(state, at)
    }

    /// `loop { body }`: the body, then `continue`.
    fn loop_expr(&mut self, e: Node<'a>) -> R<()> {
        let body = e
            .child(K::Block)
            .ok_or_else(|| ny(e.span(), "here", "this `loop`"))?;
        let label = self.label(e.index());
        if self.typed_proofs {
            self.proof_event(
                ProofEvent::LoopEntry {
                    node: e.index(),
                    owner: *self.proof_scopes.last().unwrap(),
                },
                e.span(),
            )?;
        }
        self.open();
        if self.typed_proofs {
            self.proof_event(ProofEvent::LoopHead(e.index()), e.span())?;
        }
        let v = self.block_value(body)?;
        if v.is_some() {
            self.loop_back(block_end(body))?;
        }
        let mut stmt = self.close(v.is_none());
        if v.is_some()
            && let Stmt::Block(stmts) = &mut stmt
        {
            if self.typed_proofs {
                let marker = self
                    .proof_markers
                    .insert(
                        ProofEvent::LoopJump {
                            node: e.index(),
                            backedge: true,
                        },
                        &mut self.taken,
                    )
                    .map_err(|message| Box::new(crate::codes::core_rejected(e.span(), &message)))?;
                stmts.push(marker);
            }
            stmts.push(Stmt::Cont(label.clone()));
        }
        let exits = self
            .flows
            .last()
            .is_some_and(|flow| !flow.opened_at_exits.is_empty());
        self.end_loop(e.span())?;
        self.emit(Stmt::Loop(label, Box::new(stmt)));
        if self.typed_proofs && exits {
            self.proof_event(ProofEvent::LoopExit(e.index()), e.span())?;
        }
        Ok(())
    }

    /// `while c { body }`: a `loop` that tests `c` and breaks.
    fn while_expr(&mut self, e: Node<'a>) -> R<()> {
        let (cond, body, _) = e
            .conditional_parts()
            .ok_or_else(|| ny(e.span(), "here", "this `while`"))?;
        let label = self.label(e.index());
        if self.typed_proofs {
            self.proof_event(
                ProofEvent::LoopEntry {
                    node: e.index(),
                    owner: *self.proof_scopes.last().unwrap(),
                },
                e.span(),
            )?;
        }
        self.open();
        if self.typed_proofs {
            self.proof_event(ProofEvent::LoopHead(e.index()), e.span())?;
        }
        let c = self.operand(cond)?;
        // the test's own locals end before the loop goes on or leaves
        let test: Vec<Stmt> = self
            .scopes
            .last()
            .cloned()
            .unwrap_or_default()
            .into_iter()
            .rev()
            .map(Stmt::End)
            .collect();
        let mut leave = test.clone();
        if self.typed_proofs {
            leave.push(
                self.proof_markers
                    .insert(
                        ProofEvent::LoopJump {
                            node: e.index(),
                            backedge: false,
                        },
                        &mut self.taken,
                    )
                    .map_err(|message| Box::new(crate::codes::core_rejected(e.span(), &message)))?,
            );
        }
        leave.push(Stmt::Brk(label.clone()));
        // the test failing is a way out
        let depth = self.loops.last().map_or(0, |(_, d)| *d);
        let state = self.opened_outside(depth);
        self.record_loop_exit(state, cond.span())?;
        if let Some(s) = self.scopes.last_mut() {
            s.clear();
        }
        self.emit_conditional(c, Stmt::Block(test), Stmt::Block(leave), true, e.span())?;
        self.open();
        let v = self.block_value(body)?;
        if v.is_some() {
            self.loop_back(block_end(body))?;
        }
        let inner = self.close(v.is_none());
        self.emit(inner);
        if v.is_some() {
            if self.typed_proofs {
                self.proof_event(
                    ProofEvent::LoopJump {
                        node: e.index(),
                        backedge: true,
                    },
                    block_end(body),
                )?;
            }
            self.emit(Stmt::Cont(label.clone()));
        }
        let stmt = self.close(true);
        self.end_loop(e.span())?;
        self.emit(Stmt::Loop(label, Box::new(stmt)));
        if self.typed_proofs {
            self.proof_event(ProofEvent::LoopExit(e.index()), e.span())?;
        }
        Ok(())
    }
}
