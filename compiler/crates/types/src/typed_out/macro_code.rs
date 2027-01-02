//! Split a checked expression macro into code for evaluation and typed
//! trees for placement. Source bodies and types never travel as text.
use super::*;
use crate::items::members::WitnessBounds;
use proverb_resolve::macro_code::{ExpressionBody, Template};

pub(super) type ProjectedBound = (ItemId, u32, Ty, ItemId, CallImpl);

/// Private constant binder of a checked array-result quotation. Never
/// published to the caller. The constructor records its operand slot.
pub const RESULT_COUNT: &str = "$result_count";

/// The code compiler lives above type checking in the crate graph.
/// Entries have the signature visible at `!` calls, without a body.
/// Each template is paired with a bodyless constructor in `runs`.
#[derive(Clone, serde::Serialize, serde::Deserialize, Default)]
pub struct Program {
    pub runs: Vec<t::TypedDecl>,
    // Only the library prefix can attach this. Never serialize it as
    // part of a program or inherit it in a client extension.
    #[serde(skip)]
    pub(crate) toolchain_image: Option<bytes::Bytes>,
    // A private exchange with the current backend, never part of an image.
    #[serde(skip)]
    pub(crate) local: Option<LocalImage>,
    /// Body jobs with reserved declaration headers. They are not
    /// callable as expression macros and have no runtime signature.
    pub producers: Vec<FnId>,
    // Discharged before a program is frozen or handed to an evaluator.
    #[serde(skip)]
    subjects: SubjectUses,
    #[serde(skip)]
    pub projector: Option<Projector>,
    pub templates: Vec<Constructor>,
    pub entries: Vec<(FnId, t::TypedDecl)>,
    has_array: bool,
    library_calls: std::collections::BTreeSet<usize>,
    #[serde(skip)]
    callback_impls: std::collections::BTreeSet<crate::items::ImplId>,
    #[serde(skip)]
    callback_traits: std::collections::HashSet<ItemId>,
    #[serde(skip)]
    records: std::collections::HashSet<ItemId>,
    pub arrays: Vec<(String, ArrayMethod)>,
    pub names: Vec<(String, NameOp)>,
    /// Empty and append constructors. Their operands are quote handles,
    /// never a copy of the statements accumulated so far.
    pub statements: Vec<(String, usize)>,
    /// Declaration primitives in the same checked constructor table.
    pub declarations: Vec<DeclarationOp>,
    /// For helpers returning Inits, retain the source parameter pairs
    /// whose subject indices agree before both become opaque handles.
    #[serde(serialize_with = "crate::record::sorted_map")]
    pub initializer_inputs: std::collections::HashMap<String, Vec<(u32, u32)>>,
    /// The checked view parameter of each member-list helper.
    #[serde(serialize_with = "crate::record::sorted_map")]
    pub member_inputs: std::collections::HashMap<String, Option<u32>>,
    #[serde(default, serialize_with = "crate::record::sorted_map")]
    pub parameter_inputs: std::collections::HashMap<String, u32>,
    /// Resolved Ok and Err tags, only for fallible macro entries.
    pub outcomes: Vec<(String, u32, u32)>,
}

/// The checked subject of a field requirement is erased in the guest.
/// Follow its parameter through every checked helper call, even when the
/// result is discarded. A helper may forward the subject in any slot.
#[derive(Clone, Default)]
struct SubjectUses {
    required: Vec<(FnId, u32, u32)>,
    callers: FastMap<(FnId, usize), Vec<SubjectArgument>>,
}

#[derive(Clone)]
struct SubjectArgument {
    caller: FnId,
    node: u32,
    parameter: Option<u32>,
}

impl SubjectUses {
    fn check(
        mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        producers: &[FnId],
    ) -> Result<(), Rejection> {
        let wrong = |id: FnId, node| {
            let file = sigs.fns[id.0 as usize].file;
            let reason = "field witness belongs to another subject";
            let diagnostic = proverb_syntax::Diagnostic::new(
                crate::codes::MACRO_STAGE,
                reason,
                resolved.world.file(file).parsed.tree.node(node).span(),
                "forward the subject of the field to this requirement",
            );
            Rejection {
                reason: reason.into(),
                source: Some(Box::new((file.0, diagnostic))),
            }
        };
        while let Some((id, slot, at)) = self.required.pop() {
            // A declaring entry has exactly one Struct view, indexed by S.
            if producers.contains(&id) && slot != 0 {
                return Err(wrong(id, at));
            }
            // Consume each edge once, including in recursive helper groups.
            if let Some(calls) = self.callers.remove(&(id, slot as usize)) {
                for call in calls {
                    let parameter = call
                        .parameter
                        .ok_or_else(|| wrong(call.caller, call.node))?;
                    self.required.push((call.caller, parameter, call.node));
                }
            }
        }
        Ok(())
    }
}

/// Operations on opaque names in the private evaluator. Only literals
/// depend on the use site. The other signatures are shared by all calls.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub enum NameOp {
    Literal(String),
    Concat,
    Equal,
    NotEqual,
    ErrorAt,
    Source,
    Subject,
    Field,
    Variable,
    ErrorAtSubject,
    BindVariant,
    Payloads,
    HasAttribute(ItemId),
    GetAttribute(ItemId),
    Parameters,
    ParameterName,
    RecordFields(bool),
    RecordName,
    FunctionName,
    FunctionParameters,
    ParameterMode,
    ModeEqual(bool),
    AsStruct,
    AsEnum,
    ByteLen,
}

/// A resolved standard method on a collected array. Each is lowered to
/// one checked, monomorphic signature in the private program.
#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ArrayMethod {
    Len,
    IsEmpty,
    Rev,
    Tail,
    Get { some: u32, none: u32 },
    Blank,
    Append,
    Index,
}

impl ArrayMethod {
    fn name(self) -> &'static str {
        match self {
            Self::Len => "$array_len",
            Self::Blank => "$array_blank",
            Self::Append => "$array_append",
            Self::Rev => "$array_rev",
            Self::Tail => "$array_tail",
            Self::IsEmpty => "$array_is_empty",
            Self::Get { .. } => "$array_get",
            Self::Index => "$array_index",
        }
    }
}

/// Metadata behind a bodyless operation. The first operands of a
/// helper's quote or type constructor are its opaque type arguments.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Constructor {
    /// Stored entries share the template's checked local and type tables.
    pub arms: Vec<t::Arm>,
    pub patterns: Vec<(t::NodeId, t::LocalId)>,
    pub arm_holes: Vec<t::place::ArmHole>,
    /// Absolute guest operand supplying the method result count.
    pub result_count: Option<usize>,
    /// A method expression is also a typed quote. Its private identity
    /// must be authorized by the method's reservation before placement.
    pub method: Option<std::sync::Arc<str>>,
    pub name: String,
    pub template: t::TypedDecl,
    pub captures: usize,
    pub index: bool,
    /// Only index constructors carry witnesses. Their IDs belong to template.
    pub evidence: Vec<t::ImplRef>,
    /// An unbraced Stmts template, distinct from a scoped fill body.
    pub fragment: bool,
    pub branch: Option<Branch>,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Branch {
    pub outer: t::NodeId,
    pub bindings: Vec<(t::LocalId, t::LocalId)>,
}

/// Everything a macro entry or declaration producer can observe. Omitted
/// and empty arrays are different calling conventions.
#[derive(Clone, Default, Eq, Hash, PartialEq)]
pub struct Inputs {
    /// Decoded Name arguments, distinct from the source of expression arguments.
    pub names: Vec<(usize, std::sync::Arc<str>)>,
    /// Empty unless the private call graph can reach Expr.source.
    pub spellings: Vec<std::sync::Arc<str>>,
    pub constants: Vec<(usize, t::place::Scalar)>,
    /// The immutable signature fixes tuple boundaries, including unit.
    pub tuples: Vec<(usize, Box<[t::place::Scalar]>)>,
    pub rest: Option<u32>,
    /// The second parameter receives opaque choices, in caller order.
    pub choices: Option<u32>,
    /// The parameter and its authorized, immutable declaration view.
    pub fields: Option<(u32, StructInput)>,
    pub scalar_tail: bool,
    /// Select an implementation from a completed item sequence by its
    /// output position. Never persist guest handles across evaluations.
    pub selection: Option<(usize, std::sync::Arc<str>, std::sync::Arc<str>)>,
    /// Field order, independent of the order used at the call.
    pub options: Option<Vec<Option<RecordValue>>>,
}

/// A selected destination and source in the same authorized field view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Projection {
    pub destination: u32,
    pub source: u32,
}

/// A selected quotation and the values of its holes, in source order.
/// No field type or field name is inferred from the position in this list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectedMember {
    /// Index in this returned sequence, only for an implementation.
    pub receiver: Option<usize>,
    pub trait_body: bool,
    pub captures: Vec<proverb_resolve::records::MethodCapture>,
    pub site: std::sync::Arc<str>,
    pub name: std::sync::Arc<str>,
    pub fields: Vec<u32>,
    pub lists: Vec<Vec<SelectedMember>>,
    pub choices: Vec<Vec<u32>>,
    pub constant: Option<u64>,
}

/// Keep the selected site even when interpreting its operands fails.
/// This is a value from a checked program, never a cached syntax index.
pub struct Implementation {
    pub parameters: Option<Vec<(String, Vec<ItemId>)>>,
    pub result_count: Option<u64>,
    pub requirements: Vec<FieldRequirement>,
    pub constructor: std::sync::Arc<str>,
    pub body: EvaluatedBody,
}

pub use proverb_resolve::records::{FieldRequirement, RequirementSite};

pub enum EvaluatedBody {
    Members(Vec<SelectedMember>),
    Initializers(Result<Vec<Projection>, t::place::ExpansionFailure>),
    Expression(PlaceMethod),
}

/// Keep the evaluated graph in the prepared program's lifetime. It can
/// be shared by subjects with the same inputs. Each placement supplies
/// the actual signature with its own local numbers, bindings and path.
pub type PlaceMethod = Box<
    dyn Fn(
            t::TypedDecl,
            bool,
            Option<&t::place::SubjectInput>,
            &[t::place::FieldInput],
            t::NodeId,
        ) -> Result<t::TypedDecl, t::place::NotPlaced>
        + Send
        + Sync,
>;

/// The field's checked type fixes the enum. Use its variant name so
/// source ordinals never stand in for the erased layout.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RecordValue {
    Text(String),
    Scalar(t::place::Scalar),
    Variant(String, Vec<RecordValue>),
    Record(Vec<(String, RecordValue)>),
    Array(Vec<RecordValue>),
    Repeat(Box<RecordValue>, u64),
}

/// A key can be observed even if its value has no scalar representation.
/// Distinguish unavailable data from an absent attribute.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Attribute {
    pub key: u32,
    /// The inner None is a present record's absent optional field.
    pub fields: Option<Vec<Option<RecordValue>>>,
}

pub type AttributeRows = std::sync::Arc<[Vec<Attribute>]>;

/// The input of one struct producer, shared by evaluation and its key.
/// The subject and member names are independently observable. Include
/// them in both the input and its key only for functions that read them.
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash)]
pub struct StructInput {
    pub modes: Option<std::sync::Arc<[&'static str]>>,
    pub parameters: std::sync::Arc<[String]>,
    pub arities: Option<std::sync::Arc<[u32]>>,
    pub fields: u32,
    pub name: Option<std::sync::Arc<str>>,
    pub field_names: Option<std::sync::Arc<[String]>>,
    pub attributes: Option<AttributeRows>,
}

pub type Projector = std::sync::Arc<
    dyn Fn(&str, &Inputs) -> Result<Implementation, t::place::ExpansionFailure> + Send + Sync,
>;

/// Private type parameters introduced in order of first observation.
/// Evidence is selected in each caller, never cached with the guest result.
#[derive(Default)]
pub struct ArgumentRequirement {
    pub argument: u32,
    pub discard: Option<Option<String>>,
    pub copy: Option<Option<String>>,
    pub bounds: Vec<(ItemId, Option<String>)>,
}

pub struct Expanded {
    pub template: std::sync::Arc<t::TypedDecl>,
    pub requirements: Vec<ArgumentRequirement>,
}

/// A checked program shared by all its entry points. Ordinary values
/// are keyed by parameter position. Opaque arguments have no runtime
/// identity here and are substituted only during placement.
pub type Expand = std::sync::Arc<
    dyn Fn(&t::TypedDecl, &Inputs) -> Result<Expanded, t::place::ExpansionFailure> + Send + Sync,
>;

/// Source failures carry the same diagnostic that a runtime function
/// would get. Tree-only exports can still use the plain explanation.
pub struct Rejection {
    pub reason: String,
    pub source: Option<Box<(u32, proverb_syntax::Diagnostic)>>,
}

impl From<String> for Rejection {
    fn from(reason: String) -> Self {
        Self {
            reason,
            source: None,
        }
    }
}

pub type Prepare = fn(&Resolved, proverb_target::Target, &mut Program) -> Result<Expand, Rejection>;

/// A shared function already has a checked runtime export. Include
/// dependencies selected by method resolution in its private use too.
pub(crate) struct Shared {
    pub index: usize,
    pub tree: t::TypedDecl,
    pub calls: Vec<FnId>,
}

/// Opaque captured descriptors use the same erased input handle as
/// ordinary guest parameters. Names already have a private representation.
pub(super) fn captured_handle(resolved: &Resolved, ty: Kind) -> bool {
    matches!(ty, Kind::Adt(id,_) if ["macros.param","macros.generic","macros.field","macros.variant","macros.trait","macros.attrs","macros.type","macros.expr"]
        .iter().any(|tag|resolved.world.is_lang(id,tag)))
}

/// Resolve callback evidence from checked calls, never from the spelling
/// of a closure, a generated record or its method. The ordinary dependency
/// graph and the private program must follow the same set of witnesses.
pub(crate) fn callbacks(
    resolved: &Resolved,
    sigs: &Sigs,
    body: &Body,
    source: &ExpressionBody,
) -> std::collections::BTreeSet<crate::items::ImplId> {
    body.calls
        .iter()
        .filter(|(at, call)| {
            let f = &sigs.fns[call.function.0 as usize];
            !source.in_template(**at) && !f.bounds.is_empty() && library_method(resolved, sigs, f)
        })
        .flat_map(|(_, call)| call.impls.iter().flatten())
        .filter_map(|witness| match witness {
            CallImpl::Impl { id, args, nested } if args.is_empty() && nested.is_empty() => {
                Some(*id)
            }
            _ => None,
        })
        .collect()
}

fn callback_bound(sigs: &Sigs, f: &FnSig, b: &crate::items::TraitApplication) -> bool {
    f.params.iter().any(|p| p.ty == b.receiver)
        && matches!(sigs.interner.global_kind(b.receiver), Kind::Param(_))
        && sigs.traits.get(&b.interface).is_some_and(|tr| {
            let [method] = tr.methods.as_slice() else {
                return false;
            };
            let method = &sigs.fns[method.0 as usize];
            tr.bounds.is_empty()
                && tr.equalities.is_empty()
                && matches!(method.receiver, Some((Mode::Val, _)))
                && !method.logic
                && !method.erase
                && method.needs.is_empty()
                && method.ret_mode == Mode::Val
                && method.params.iter().all(|p| p.mode == Mode::Val)
        })
}

fn array_get(resolved: &Resolved, sigs: &Sigs, n: Node<'_>) -> R<ArrayMethod> {
    let world = &resolved.world;

    let Some(adt) = world.lang_item("option").and_then(|id| sigs.adts.get(&id)) else {
        return unsupported(n, "array access needs the standard Option");
    };
    let variant = |size| {
        adt.variants
            .iter()
            .position(|v| v.payload.len() == size)
            .map(|i| i as u32)
    };
    let (Some(some), Some(none)) = (variant(1), variant(0)) else {
        return unsupported(n, "invalid Option for array access");
    };
    Ok(ArrayMethod::Get { some, none })
}

// Private methods used by ordinary library loops. The selected method's
// checked identity and language attribute authorize its erased instances.
fn array_primitive(resolved: &Resolved, sigs: &Sigs, f: &FnSig) -> R<Option<ArrayMethod>> {
    let world = &resolved.world;
    let file = world.file(f.file);
    if !world.in_std(file.module)
        || !matches!(f.receiver, Some((Mode::Val, _)))
        || !matches!(f.self_ty.map(|t|sigs.interner.global_kind(t)),Some(Kind::Adt(id,_)) if world.is_lang(id,"macros.const_array"))
    {
        return Ok(None);
    }
    let node = file.parsed.tree.node(f.node);
    Ok(
        match proverb_resolve::lang_attr(node, &file.text).as_deref() {
            Some("macros.const_array.count") => Some(ArrayMethod::Len),
            Some("macros.const_array.blank") => Some(ArrayMethod::Blank),
            Some("macros.const_array.append") => Some(ArrayMethod::Append),
            Some("macros.const_array.at") => Some(array_get(resolved, sigs, node)?),
            _ => None,
        },
    )
}

/// An ordinary library method on literal data or arrays keeps its generic parameters
/// and body in the guest. Require a value or shared receiver, no hidden obligations
/// and a checked implementation. No method name selects its behavior.
fn library_method(resolved: &Resolved, sigs: &Sigs, f: &FnSig) -> bool {
    let file = resolved.world.file(f.file);
    if !resolved.world.in_std(file.module)
        || f.trait_owner.is_some()
        || !matches!(f.receiver, Some((Mode::Val | Mode::Shr, _)))
        || f.logic
        || f.erase
        || !f.needs.is_empty()
        || !f.bounds.iter().all(|b| callback_bound(sigs, f, b))
        || f.ret_mode != Mode::Val
        || !f.ret_places.is_empty()
        || f.params.iter().any(|p| p.mode != Mode::Val)
        || !matches!(f.self_ty.map(|ty| sigs.interner.global_kind(ty)), Some(Kind::Adt(id,_)) if sigs.adts.get(&id).is_some_and(|a| a.literal) || resolved.world.is_lang(id, "macros.const_array"))
    {
        return false;
    }
    let decl = file.parsed.tree.node(f.node);
    decl.child(K::Block).is_some()
        && [K::TrustedNote, K::Attr, K::Needs]
            .iter()
            .all(|&k| decl.child(k).is_none())
}

/// The compiler's own integer language items carry the operation and
/// width. Only their ordinary checked signatures may enter the guest.
fn integer_primitive(resolved: &Resolved, sigs: &Sigs, f: &FnSig) -> bool {
    let file = resolved.world.file(f.file);
    if !resolved.world.in_std(file.module)
        || !f
            .self_ty
            .is_some_and(|t| matches!(sigs.interner.global_kind(t), Kind::Int(_)))
        || !matches!(f.receiver, Some((Mode::Val, _)))
        || f.logic
        || f.erase
        || !f.generics.is_empty()
        || !f.needs.is_empty()
        || f.ret_mode != Mode::Val
        || !f.ret_places.is_empty()
    {
        return false;
    }
    let n = file.parsed.tree.node(f.node);
    n.child(K::TrustedNote).is_none()
        && n.child(K::Block).is_none()
        && proverb_resolve::lang_attr(n, &file.text)
            .is_some_and(|key| key.starts_with("intrinsic."))
}

/// One private constructor operand per existential opening. The handle
/// travels with type arguments, never with the template's value locals.
struct FieldCapture {
    descriptor: Option<Ty>,
    operand: u32,
    parameter: usize,
    receiver: Ty,
    bounds: WitnessBounds,
}

fn field_captures(
    resolved: &Resolved,
    sigs: &Sigs,
    body: &Body,
    f: &FnSig,
    source: &mut ExpressionBody,
) -> R<FastMap<u32, Vec<FieldCapture>>> {
    let mut fields = FastMap::default();
    if body.opened.is_empty() {
        return Ok(fields);
    }
    let tree = &resolved.world.file(f.file).parsed.tree;
    let view = crate::ty::View {
        global: &sigs.interner,
        local: &body.local,
    };
    for q in &mut source.templates {
        let mut selected = Vec::<FieldCapture>::new();
        let mut seen = std::collections::HashSet::new();
        let mut values = Vec::new();
        for &index in &q.splices {
            let site = tree.node(index);
            let Some(field) = selector_parent(site) else {
                // A stored variable splice can get its opaque type from
                // its active declaration. Capture the handle once more as
                // a type argument, without adding any trait assumptions.
                if site.kind() == K::Splice
                    && site.parent().is_some_and(|p| p.index() == q.node)
                    && let Some(&index_ty) = body.exprs.get(&index)
                    && let Kind::Param(slot) = view.kind(index_ty)
                    && slot as usize >= f.generics.len()
                    && let operand = inner(site)?.index()
                    && let Some(&ty) = body.exprs.get(&operand)
                    && matches!(view.kind(ty), Kind::Adt(id, _) if resolved.world.is_lang(id, "macros.var"))
                {
                    if seen.insert(slot as usize) {
                        selected.push(FieldCapture {
                            descriptor: None,
                            operand,
                            parameter: slot as usize,
                            receiver: index_ty,
                            bounds: WitnessBounds::default(),
                        });
                    }
                    values.push(index);
                    continue;
                }
                // An expression witness supplies both a value and the
                // hidden type of that value. Repeated reads share the type.
                if site.kind() == K::Splice
                    && let Some(&index_ty) = body.exprs.get(&index)
                    && let operand = inner(site)?.index()
                    && let Some(&ty) = body.exprs.get(&operand)
                    && let Some((_, binders, snapshot)) =
                        crate::items::members::expression_scope(&resolved.world, &view, ty)
                    && let receiver = match view.kind(index_ty) {
                        Kind::Std(Std::Snap, args) if snapshot => view.list(args)[0],
                        _ => index_ty,
                    }
                    && let Kind::Param(slot) = view.kind(receiver)
                    && slot as usize >= f.generics.len()
                    && seen.insert(slot as usize)
                {
                    let Some(bounds) = crate::items::members::witness_evidence(&view, binders)
                    else {
                        return unsupported(site, "invalid expression witness");
                    };
                    selected.push(FieldCapture {
                        descriptor: None,
                        operand,
                        parameter: slot as usize,
                        receiver,
                        bounds,
                    });
                }
                values.push(index);
                continue;
            };
            let Some(&receiver) = body.exprs.get(&field.index()) else {
                // Member templates are checked in their own body.
                values.push(index);
                continue;
            };
            // Evidence refers to the field's carrier even when the
            // selected expression is its snapshot.
            let receiver = match view.kind(receiver) {
                Kind::Std(Std::Snap, args) => view.list(args)[0],
                _ => receiver,
            };
            let Kind::Param(slot) = view.kind(receiver) else {
                values.push(index);
                continue;
            };
            let parameter = slot as usize;
            if parameter < f.generics.len() {
                values.push(index);
                continue;
            }
            if !seen.insert(parameter) {
                continue;
            }
            let operand = inner(site)?.index();
            let Some(&ty) = body.exprs.get(&operand) else {
                return unsupported(site, "missing field operand");
            };
            let (descriptor, bounds) = if let Some((_, bounds)) =
                crate::items::members::field_evidence(&resolved.world, &view, ty)
            {
                (None, bounds)
            } else if matches!(view.kind(ty),Kind::Adt(id,_) if resolved.world.is_lang(id,"macros.field"))
            {
                let Some(&subject) = field
                    .children()
                    .find(|c| !c.is_token())
                    .and_then(|base| body.exprs.get(&base.index()))
                else {
                    return unsupported(site, "missing descriptor subject");
                };
                (Some(subject), WitnessBounds::default())
            } else {
                return unsupported(site, "missing checked field witness");
            };
            selected.push(FieldCapture {
                descriptor,
                operand,
                parameter,
                receiver,
                bounds,
            });
        }
        if !selected.is_empty() {
            q.splices = values;
            fields.insert(q.node, selected);
        }
    }
    Ok(fields)
}

fn selector_parent(site: Node<'_>) -> Option<Node<'_>> {
    let field = site.parent()?;
    (field.kind() == K::FieldExpr && field.child(K::Dot)?.index() < site.index()).then_some(field)
}

pub(super) struct Run<'a> {
    fields: FastMap<u32, Vec<FieldCapture>>,
    path: &'a str,
    source: &'a ExpressionBody,
    pub(super) ret: Ty,
    inputs: std::cell::OnceCell<Vec<t::Param>>,
    shapes: std::cell::RefCell<Vec<(u32, usize, Ty)>>,
    arrays: std::cell::RefCell<Vec<ArrayCall>>,
    names: std::cell::RefCell<Vec<(String, NameOp, u32)>>,
    staged_quotes: std::cell::RefCell<proverb_syntax::hash::FastSet<u32>>,
    repetition: std::cell::OnceCell<u32>,
    declarations: std::cell::OnceCell<u32>,
    parameters: std::cell::RefCell<Vec<DeclarationOp>>,
    requirements: std::cell::RefCell<Vec<(DeclarationOp, Option<u32>, u32)>>,
}

struct ArrayCall {
    name: String,
    method: ArrayMethod,
    at: u32,
    receiver: u32,
}

impl Run<'_> {
    fn shape(&self, node: u32, arg: usize) -> String {
        format!("{}::$index{node}_{arg}", self.path)
    }

    fn captures(&self, at: u32) -> Vec<t::Expr> {
        self.inputs
            .get()
            .into_iter()
            .flatten()
            .map(|p| {
                let place = t::Expr {
                    node: t::NodeId(at),
                    ty: p.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Local(p.local),
                };
                t::Expr {
                    node: place.node,
                    ty: p.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Use {
                        place: Box::new(place),
                        mode: t::UseMode::Copy,
                    },
                }
            })
            .collect()
    }
}

#[derive(Clone, Copy)]
pub(super) enum Form<'a> {
    /// Ordinary runtime code copied into the private execution closure.
    Shared,
    Run(&'a Run<'a>),
    Quote(&'a Template),
}

fn name(path: &str, q: &Template) -> String {
    format!("{path}::$quote{}", q.node)
}

fn inner(n: Node<'_>) -> R<Node<'_>> {
    Emit::template_code(n).ok_or_else(|| Unsupported::new(n.index(), "missing template expression"))
}

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum DeclarationOp {
    Require(std::sync::Arc<RequirementSite>),
    /// An expression reading field `1` of the variable `0`.
    Project,
    /// A singleton initializer list from a field and an expression.
    Initialize,
    /// A fresh handle, scoped to this evaluation.
    Receiver,
    /// An implicit self read. Distinct from every fresh Var::receiver().
    FragmentReceiver,
    /// A singleton declaration. Its name is either fixed at the site
    /// or supplied as the first operand. Field operands follow in order.
    Member {
        site: std::sync::Arc<str>,
        name: Option<std::sync::Arc<str>>,
        fields: usize,
        lists: bool,
        /// In source order, a fixed name or one field-list operand.
        layout: Vec<Option<String>>,
        field: bool,
        linear: bool,
        choices: usize,
        constant: bool,
    },
    /// Bind a receiver and its list of initializers in the reserved header.
    Implementation(std::sync::Arc<str>),
    Members(std::sync::Arc<str>),
    Attach(std::sync::Arc<str>),
    WithParameters,
    Parameter {
        site: std::sync::Arc<str>,
        bounds: Vec<ItemId>,
    },
}

impl DeclarationOp {
    fn member(resolved: &Resolved, site: &crate::items::members::Member) -> Self {
        if matches!(
            site.declaration,
            crate::items::members::Declaration::Attach { .. }
        ) {
            return Self::Attach(site.constructor.clone());
        }
        let mut layout = Vec::new();
        let mut linear = false;
        if let crate::items::members::Declaration::Record(record) = &site.declaration {
            let file = resolved.world.file(record.file);
            let decl = file.parsed.tree.node(record.node);
            linear = decl
                .children()
                .filter(|n| n.kind() == K::Bounds)
                .flat_map(|n| n.children())
                .any(|n| n.child(K::Bang).is_some());
            if let Some(list) = decl
                .child(K::FieldList)
                .or_else(|| decl.child(K::VariantList))
            {
                for field in list.children().filter(|n| !n.is_token()) {
                    layout.push(
                        field
                            .child(K::Ident)
                            .map(|name| name.text(&file.text).to_owned()),
                    );
                }
            } else if let Some(list) = decl.child(K::TupleFieldList) {
                layout.extend(
                    list.children()
                        .filter(|n| n.kind() == K::TupleField)
                        .enumerate()
                        .map(|(i, _)| Some(i.to_string())),
                );
            }
        }
        Self::Member {
            site: site.constructor.clone(),
            name: site.spelling.clone(),
            fields: site.fields.len(),
            choices: site.choice_operands().len(),
            layout,
            linear,
            field: matches!(
                site.declaration,
                crate::items::members::Declaration::Field(_)
            ),
            lists: matches!(
                site.declaration,
                crate::items::members::Declaration::Record(_)
            ),
            constant: matches!(
                site.declaration,
                crate::items::members::Declaration::Constant { .. }
                    | crate::items::members::Declaration::Forwarded {
                        operand: Some(_),
                        ..
                    }
            ),
        }
    }
}

impl DeclarationOp {
    pub fn signature(&self) -> (&str, usize) {
        match self {
            Self::Require(site) => (&site.name, 1 + usize::from(site.message)),
            Self::Project => ("$project", 2),
            Self::Initialize => ("$initialize", 2),
            Self::Receiver => ("$receiver", 0),
            Self::FragmentReceiver => ("$fragment_receiver", 0),
            Self::Member {
                site,
                name,
                fields,
                constant,
                choices,
                ..
            } => (
                site,
                fields + choices + usize::from(name.is_none()) + usize::from(*constant),
            ),
            Self::Implementation(name) | Self::Attach(name) => (name, 2),
            Self::Members(name) => (name, 1),
            Self::WithParameters => ("$with_parameters", 2),
            Self::Parameter { site, .. } => (site, 1),
        }
    }
}

const EMPTY: &str = "$statements_empty";
const APPEND: &str = "$statements_append";

impl<'a> Emit<'a> {
    // The erased representations of type arguments and expressions
    // are opaque. Only the supplied constructor table distinguishes
    // them. The source program has no names for these parameters.
    pub(super) fn handle(&mut self, at: Node<'_>) -> R<t::TyId> {
        let Some(expr) = self.resolved.world.lang_item("macros.expr") else {
            return unsupported(at, "missing expression code");
        };
        let path = self.path(item_path(self.resolved, self.sigs, expr));
        let unit = self.intern(t::Ty::Tuple(vec![]));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: vec![unit],
            indices: vec![],
        }))
    }

    /// Materialize the checked fields in declaration order. All values
    /// have already been checked in the caller, including any named
    /// constant's initializer. The completed record never runs at runtime.
    pub(super) fn macro_options(&mut self, call: Node<'a>, id: ItemId, ty: Ty) -> R<t::Expr> {
        let sigs = self.sigs;
        let adt = &sigs.adts[&id];
        let option = self.resolved.world.lang_item("option");
        let mut given = crate::ty::FastMap::default();
        for n in call.children().filter(|c| c.kind() == K::MacroOption) {
            let (Some(key), Some(value)) =
                (n.child(K::Ident), n.children().find(|c| !c.is_token()))
            else {
                return unsupported(n, "incomplete named option");
            };
            if given.insert(key.text(self.text), value).is_some() {
                return unsupported(key, "repeated named option");
            }
        }
        let reader = crate::items::Reader::new(self.resolved);
        let mut fields = Vec::with_capacity(adt.fields.len());
        for field in &adt.fields {
            let inner = crate::templates::option_payload(sigs, option, field.ty);
            let source = given.remove(field.name.as_str());
            let at = source.unwrap_or(call);
            let supplied = if let Some(value) = source {
                let ty = inner.unwrap_or(field.ty);
                let constant = crate::constants::macro_scalar(&reader, sigs, self.file, value, ty)
                    .map_err(|_| {
                        Unsupported::new(value.index(), "a macro option with no known value")
                    })?;
                Some(self.constant_expr(value, &constant, ty, None)?)
            } else {
                None
            };
            let expr = if inner.is_some() {
                let fields: Vec<_> = supplied.into_iter().collect();
                let Some(variant) = option
                    .and_then(|i| sigs.adts.get(&i))
                    .and_then(|a| a.variants.iter().find(|v| v.payload.len() == fields.len()))
                else {
                    return unsupported(at, "invalid standard Option");
                };
                t::Expr {
                    node: t::NodeId(at.index()),
                    ty: self.ty(at, field.ty)?,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Variant {
                        variant: variant.name.clone(),
                        fields,
                    },
                }
            } else if let Some(expr) = supplied {
                expr
            } else {
                return unsupported(call, "missing required option");
            };
            fields.push((field.name.clone(), expr));
        }
        if !given.is_empty() {
            return unsupported(call, "unknown named option");
        }
        Ok(t::Expr {
            node: t::NodeId(call.index()),
            ty: self.ty(call, ty)?,
            role: t::Role::Runtime,
            kind: t::ExprKind::Struct {
                fields,
                definition: None,
                base: None,
            },
        })
    }

    pub(super) fn code_result(&self, ty: Ty) -> bool {
        let world = &self.resolved.world;
        let Kind::Adt(result, args) = self.view.kind(ty) else {
            return false;
        };
        let [_, err] = self.view.list(args) else {
            return false;
        };
        world.lang_item("result") == Some(result)
            && matches!(self.view.kind(*err),Kind::Adt(id,_) if world.lang_item("macros.error") == Some(id))
    }

    pub(super) fn struct_view_type(&mut self, at: Node<'_>) -> R<t::Ty> {
        let Some(array) = self.resolved.world.lang_item("macros.const_array") else {
            return unsupported(at, "missing field view type");
        };
        let field = self.handle(at)?;
        Ok(t::Ty::Adt {
            path: self.path(item_path(self.resolved, self.sigs, array)),
            args: vec![field],
            indices: vec![],
        })
    }

    /// Projection on a declaration descriptor, distinguished by the
    /// checked receiver and output types. A user record may also have a
    /// member called `name` or `fields`.
    pub(super) fn view_projection(&self, n: Node<'_>, receiver: &str, result: &str) -> bool {
        matches!(self.form, Some(Form::Run(_)))
            && matches!(crate::check::first_expr(n).and_then(|base|self.body.exprs.get(&base.index()))
                .map(|&ty|self.view.kind(ty)),
                Some(Kind::Adt(id,_)) if self.resolved.world.lang_item(receiver)==Some(id))
            && matches!(self.body.exprs.get(&n.index()).map(|&ty|self.view.kind(ty)),
                Some(Kind::Adt(id,_)) if self.resolved.world.lang_item(result)==Some(id))
    }

    /// The struct view is a pack of fields. Its type is an independent
    /// index, including for an empty struct. Evaluate the receiver once
    /// before reading that index so any effects of a helper are retained.
    pub(super) fn subject_index(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "expected a declaration view");
        };
        let missing = || Unsupported::new(n.index(), "missing subject type argument");
        let base = crate::check::first_expr(n).ok_or_else(missing)?;
        let Kind::Adt(_, args) = self
            .view
            .kind(*self.body.exprs.get(&base.index()).ok_or_else(missing)?)
        else {
            return Err(missing());
        };
        let [subject] = self.view.list(args) else {
            return Err(missing());
        };
        let Kind::Param(slot) = self.view.kind(*subject) else {
            return Err(missing());
        };
        let index = run
            .captures(n.index())
            .into_iter()
            .nth(slot as usize)
            .ok_or_else(missing)?;
        let receiver = self.value(base)?;
        Ok(self.node_expr(
            n,
            index.ty,
            t::ExprKind::Block(t::Block {
                node: t::NodeId(n.index()),
                ty: index.ty,
                stmts: vec![t::Stmt::Expr(receiver)],
                tail: Some(Box::new(index)),
            }),
        ))
    }

    pub(super) fn parameter_view(&self, n: Node<'_>) -> bool {
        if !self.view_projection(n, "macros.struct", "macros.const_array")
            && !self.view_projection(n, "macros.enum", "macros.const_array")
            && !self.view_projection(n, "macros.decl", "macros.const_array")
        {
            return false;
        }
        let Some(&ty) = self.body.exprs.get(&n.index()) else {
            return false;
        };
        let Kind::Adt(_, args) = self.view.kind(ty) else {
            return false;
        };
        let [tag] = self.view.list(args) else {
            return false;
        };
        matches!(self.view.kind(*tag),Kind::Adt(id,_) if self.resolved.world.is_lang(id,"macros.generic"))
    }

    pub(super) fn projected_name(&self, n: Node<'_>) -> Option<NameOp> {
        if self.view_projection(n, "macros.record", "macros.const_array") {
            Some(NameOp::RecordFields(false))
        } else if self.view_projection(n, "macros.record", "macros.name") {
            Some(NameOp::RecordName)
        } else if self.parameter_view(n) {
            Some(NameOp::Parameters)
        } else if self.view_projection(n, "macros.generic", "macros.name") {
            Some(NameOp::ParameterName)
        } else if self.view_projection(n, "macros.binding", "macros.const_array") {
            Some(NameOp::Payloads)
        } else if self.view_projection(n, "macros.struct", "macros.name")
            || self.view_projection(n, "macros.enum", "macros.name")
            || self.view_projection(n, "macros.decl", "macros.name")
        {
            Some(NameOp::Subject)
        } else if self.view_projection(n, "macros.fn", "macros.name") {
            Some(NameOp::FunctionName)
        } else if self.view_projection(n, "macros.fn", "macros.const_array") {
            Some(NameOp::FunctionParameters)
        } else if self.view_projection(n, "macros.param", "macros.mode") {
            Some(NameOp::ParameterMode)
        } else if self.view_projection(n, "macros.field", "macros.name")
            || self.view_projection(n, "macros.variant", "macros.name")
        {
            Some(NameOp::Field)
        } else {
            None
        }
    }

    pub(super) fn is_initializer_list(&self, n: Node<'_>) -> bool {
        self.fragment_list(n, "macros.init")
    }

    pub(super) fn fragment_list(&self, n: Node<'_>, category: &str) -> bool {
        let Some(&ty) = self.body.exprs.get(&n.index()) else {
            return false;
        };
        let Kind::Adt(sequence, args) = self.view.kind(ty) else {
            return false;
        };
        let world = &self.resolved.world;
        world.lang_item("macros.fragments") == Some(sequence)
            && matches!(self.view.list(args),[arg] if matches!(self.view.kind(*arg),Kind::Adt(tag,_) if world.lang_item(category)==Some(tag)))
    }

    pub(super) fn collect_projections(
        &self,
        store: &mut crate::ty::Types<'_>,
        subject: Ty,
        interface: ItemId,
        projected: &mut Vec<ProjectedBound>,
    ) {
        // Carry direct where clauses of the form Self::Item: Trait.
        // The same reduction and evidence query applies to ModelOf<Self>.
        use crate::ty::Store;
        for implied in &self.sigs.traits[&interface].bounds {
            let Kind::Associated(owner, member, args, indices) = store.kind(implied.receiver)
            else {
                continue;
            };
            if !implied.arguments.is_empty()
                || store.len(indices) != 0
                || store.len(args) != 1
                || !matches!(store.kind(store.at(args, 0)), Kind::Param(0))
            {
                continue;
            }
            let applied = store.subst(implied.receiver, &[subject]);
            let actual = crate::projection::direct(self.sigs, store, self.owner, applied);
            if let Some(met) = crate::founded::projection_evidence(
                self.sigs,
                store,
                self.owner,
                self.assumed,
                implied.interface,
                &[actual],
            ) {
                projected.push((owner, member, actual, implied.interface, met));
            }
        }
    }

    pub(super) fn emit_projections(
        &mut self,
        at: Node<'a>,
        projected: Vec<ProjectedBound>,
    ) -> R<Vec<t::place::ProjectionInput>> {
        let mut projections = Vec::new();
        for (owner, token, actual, interface, met) in projected {
            let file = self
                .resolved
                .world
                .file(self.resolved.world.item(owner).file);
            let member = file.parsed.tree.node(token).text(&file.text).to_string();
            projections.push(t::place::ProjectionInput {
                owner: self.path(item_path(self.resolved, self.sigs, owner)),
                member,
                ty: self.ty(at, actual)?,
                bound: self.trait_ref(
                    at,
                    &crate::items::TraitApplication {
                        receiver: actual,
                        interface,
                        arguments: vec![],
                    },
                )?,
                evidence: self.impl_ref(at, &met)?,
            });
        }
        Ok(projections)
    }

    /// Resolve executed requirements against this subject, after the guest
    /// cache lookup. The guest supplied only ordinals and checked sites.
    pub(super) fn method_fields(
        &mut self,
        at: Node<'a>,
        subject: ItemId,
        receiver: Option<t::TyId>,
        requirements: &[FieldRequirement],
    ) -> R<Vec<t::place::FieldInput>> {
        if requirements.is_empty() {
            return Ok(vec![]);
        }
        let receiver = match (receiver, self.owner) {
            (Some(ty), _) => ty,
            // Associated methods have an implementation subject even
            // when none of their arguments is a runtime receiver.
            (None, Some(owner)) => self.ty(at, self.sigs.impls[owner.0 as usize].self_ty)?,
            _ => return unsupported(at, "a field witness needs a method subject"),
        };
        let adt = &self.sigs.adts[&subject];

        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let mut checked = Vec::with_capacity(requirements.len());
        for request in requirements {
            let Some(field) = crate::items::members::required_member(adt, request, |name| {
                self.resolved.listed_in_spec(subject, name) != Some(false)
            }) else {
                return unsupported(at, "expected a visible field of this subject");
            };
            let missing = |name: &str| Unsupported {
                node: at.index(),
                what: format!("field `{}` requires `{name}`", field.name),
                problem: Some(SourceProblem::MacroExpansion),
            };
            if request.site.copy && !self.is_copy(field.ty) {
                return Err(missing("Copy"));
            }
            if request.site.discard
                && !crate::items::members::field_discard(self.sigs, self.owner, field.ty)
            {
                return Err(missing("Discard"));
            }
            let mut proofs = Vec::new();
            let mut projected = Vec::new();
            for &interface in &request.site.traits {
                let proof = crate::founded::projection_evidence(
                    self.sigs,
                    &mut store,
                    self.owner,
                    self.assumed,
                    interface,
                    &[field.ty],
                )
                .ok_or_else(|| missing(&self.resolved.world.item(interface).name))?;
                self.collect_projections(&mut store, field.ty, interface, &mut projected);
                proofs.push((interface, proof));
            }
            checked.push((
                field,
                request.site.discard,
                request.site.copy,
                proofs,
                projected,
            ));
        }
        self.read_more(at, store.into_local())?;
        let mut inputs = Vec::with_capacity(checked.len());
        for ((field, discard, copy, proofs, projected), request) in
            checked.into_iter().zip(requirements)
        {
            let ty = self.ty(at, field.ty)?;
            let mut evidence = Vec::new();
            for (interface, proof) in proofs {
                let bound = self.trait_ref(
                    at,
                    &crate::items::TraitApplication {
                        receiver: field.ty,
                        interface,
                        arguments: vec![],
                    },
                )?;
                evidence.push((bound, self.impl_ref(at, &proof)?));
            }
            let projections = self.emit_projections(at, projected)?;
            inputs.push(t::place::FieldInput {
                projections,
                subject: receiver,
                payload: request.payload.as_ref().map(|o| o.handle),
                name: field.name.into_owned(),
                ty,
                discard,
                copy,
                evidence,
            });
        }
        Ok(inputs)
    }

    pub(super) fn argument_witnesses(
        &mut self,
        n: Node<'a>,
        args: &[t::Expr],
        callee: &mut t::Callee,
    ) -> R<()> {
        let Some((templates, counts)) = self.placement else {
            return Ok(());
        };
        let path = &self.paths[callee.item.0 as usize];
        let actuals = || {
            n.children()
                .filter(|c| !c.is_token() && c.kind() != K::MacroOption)
                .skip(1)
        };
        let result = templates
            .requirements(path, args, counts, || {
                Ok(actuals()
                    .map(|arg| std::sync::Arc::from(arg.text(self.text)))
                    .collect())
            })
            .map_err(|why| Unsupported {
                node: why
                    .argument
                    .and_then(|i| actuals().nth(i as usize))
                    .unwrap_or(n)
                    .index(),
                what: why.reason,
                problem: Some(SourceProblem::MacroExpansion),
            })?;
        let Some(result) = result.filter(|r| !r.requirements.is_empty()) else {
            return Ok(());
        };
        let nodes = actuals().collect::<Vec<_>>();
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let mut evidence = vec![];
        for req in &result.requirements {
            let i = req.argument as usize;
            let Some((&at, arg)) = nodes.get(i).zip(args.get(i)) else {
                return unsupported(n, "missing required argument");
            };
            let Some(&ty) = self.body.exprs.get(&at.index()) else {
                return unsupported(at, "missing argument type");
            };
            let missing = |name: &str, note: &Option<String>| Unsupported {
                node: at.index(),
                what: format!(
                    "argument requires `{name}`{}",
                    note.as_ref().map_or_else(String::new, |s| format!(": {s}"))
                ),
                problem: Some(SourceProblem::MacroExpansion),
            };
            if let Some(note) = &req.copy
                && !self.is_copy(ty)
            {
                return Err(missing("Copy", note));
            }
            if let Some(note) = &req.discard
                && (matches!(self.view.kind(ty),crate::ty::Kind::Param(slot) if self.generics.get(slot as usize).is_some_and(|g|g.maybe_linear && !g.copy))
                    || crate::dropping::ending(&mut store, self.sigs, &[], ty)
                        != Some(crate::dropping::Ending::Free))
            {
                return Err(missing("Discard", note));
            }
            callee.types.push(arg.ty);
            for (interface, note) in &req.bounds {
                let proof = crate::founded::projection_evidence(
                    self.sigs,
                    &mut store,
                    self.owner,
                    self.assumed,
                    *interface,
                    &[ty],
                )
                .ok_or_else(|| missing(&self.resolved.world.item(*interface).name, note))?;
                evidence.push((at, proof));
            }
        }
        self.read_more(n, store.into_local())?;
        for (at, proof) in evidence {
            callee.impls.push(self.impl_ref(at, &proof)?);
        }
        Ok(())
    }

    pub(super) fn require_field(&mut self, n: Node<'a>, receiver: u32) -> R<t::Expr> {
        let missing = || Unsupported::new(n.index(), "missing checked field requirement");
        let ty = *self.body.exprs.get(&n.index()).ok_or_else(missing)?;
        let (subject, bounds) = if let Some((_, binders, _)) =
            crate::items::members::expression_scope(&self.resolved.world, &self.view, ty)
        {
            let bounds =
                crate::items::members::witness_evidence(&self.view, binders).ok_or_else(missing)?;
            (None, bounds)
        } else {
            let (subject, bounds) =
                crate::items::members::field_evidence(&self.resolved.world, &self.view, ty)
                    .ok_or_else(missing)?;
            (Some(subject), bounds)
        };
        let arg = self.value(self.node(receiver))?;
        let message = n
            .child(K::Args)
            .and_then(|args| args.children().find(|c| !c.is_token()))
            .map(|arg| self.value(arg))
            .transpose()?;
        self.field_requirement(n, arg, subject, bounds, message)
    }

    fn field_requirement(
        &mut self,
        n: Node<'a>,
        arg: t::Expr,
        subject: Option<Ty>,
        WitnessBounds {
            discard,
            copy,
            traits,
        }: WitnessBounds,
        message: Option<t::Expr>,
    ) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "field requirement outside computation");
        };
        let op = DeclarationOp::Require(std::sync::Arc::new(RequirementSite {
            expression: subject.is_none().then(|| {
                traits
                    .iter()
                    .map(|&id| item_path(self.resolved, self.sigs, id))
                    .collect()
            }),
            message: message.is_some(),
            name: format!("{}::$require{}", run.path, n.index()).into(),
            traits,
            discard,
            copy,
        }));
        let slot = match subject.map(|ty| self.view.kind(ty)) {
            Some(Kind::Param(slot)) => Some(slot),
            None => None,
            _ => return unsupported(n, "expected a generic field subject"),
        };
        run.requirements
            .borrow_mut()
            .push((op.clone(), slot, n.index()));
        let mut operands = vec![arg];
        operands.extend(message);
        self.declaration_op(n, op, operands)
    }

    pub(super) fn declaration_op(
        &mut self,
        at: Node<'a>,
        op: DeclarationOp,
        args: Vec<t::Expr>,
    ) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(at, "declaration outside macro evaluation");
        };
        run.declarations.get_or_init(|| at.index());
        let ty = self.handle(at)?;
        Ok(self.fragments(at, ty, op.signature().0, args))
    }

    pub(super) fn implementation_quote(&mut self, at: Node<'a>) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(at, "expected a declaring macro");
        };
        let Some(q) = run.source.templates.iter().find(|q| q.node == at.index()) else {
            return unsupported(at, "missing implementation quote");
        };
        let site = self
            .sigs
            .impl_quote(self.file, at.index())
            .ok_or_else(|| Unsupported::new(at.index(), "missing method header"))?;
        if site.body.expression().is_some() {
            if let Some(hole) = at
                .child(K::ImplItem)
                .and_then(|i| i.child(K::Generics))
                .and_then(|g| g.child(K::Splice))
            {
                let params = self.value(inner(hole)?)?;
                let body = self.staged(at, Form::Run(run), true)?;
                return self.declaration_op(at, DeclarationOp::WithParameters, vec![params, body]);
            }
            return self.staged(at, Form::Run(run), true);
        }
        if matches!(site.body, crate::items::generated::MethodBody::Methods(_)) {
            let methods = match self.sigs.member_quote(self.file, at.index()) {
                Some(methods) => self.member_list(at, methods)?,
                None => self.empty_fragments(at)?,
            };
            return self.declaration_op(
                at,
                DeclarationOp::Members(site.constructor.clone()),
                vec![methods],
            );
        }
        if matches!(site.body, crate::items::generated::MethodBody::Members) {
            let [list] = q.splices.as_slice() else {
                return unsupported(at, "expected one member list");
            };
            let items = self.value(inner(self.node(*list))?)?;
            return self.declaration_op(
                at,
                DeclarationOp::Members(site.constructor.clone()),
                vec![items],
            );
        }
        let (receiver, list, bind) = match (site.body.implicit(), q.splices.as_slice()) {
            (None, [me, list]) => (self.value(inner(self.node(*me))?)?, *list, None),
            (Some(token), [list]) => {
                // Literal `self` introduces just one fresh binding, even for
                // an empty loop. Use this binding in every nested fill.
                let token = self.node(token);
                let init = self.declaration_op(token, DeclarationOp::Receiver, vec![])?;
                let ty = init.ty;
                let local = self.declare(token, "$receiver", ty, false);
                let bind = t::Stmt::Let {
                    pat: t::Pat {
                        node: t::NodeId(token.index()),
                        ty,
                        kind: t::PatKind::Bind {
                            local,
                            mode: t::BindMode::ByValue,
                            sub: None,
                        },
                    },
                    init: Some(init),
                    els: None,
                    name: None,
                };
                (self.handle_use(token, ty, local), *list, Some(bind))
            }
            _ => return unsupported(at, "expected a receiver and an initializer list"),
        };
        let items = self.value(inner(self.node(list))?)?;
        let value = self.declaration_op(
            at,
            DeclarationOp::Implementation(site.constructor.clone()),
            vec![receiver, items],
        )?;
        let Some(bind) = bind else { return Ok(value) };
        Ok(self.node_expr(
            at,
            value.ty,
            t::ExprKind::Block(t::Block {
                node: t::NodeId(at.index()),
                ty: value.ty,
                stmts: vec![bind],
                tail: Some(Box::new(value)),
            }),
        ))
    }

    fn handle_use(&mut self, n: Node<'_>, ty: t::TyId, local: t::LocalId) -> t::Expr {
        let place = self.node_expr(n, ty, t::ExprKind::Local(local));
        self.node_expr(
            n,
            ty,
            t::ExprKind::Use {
                place: Box::new(place),
                mode: t::UseMode::Copy,
            },
        )
    }

    pub(super) fn member_list(
        &mut self,
        n: Node<'a>,
        members: &[crate::items::members::Member],
    ) -> R<t::Expr> {
        self.join_entries(n, members, |emit, member| {
            if let crate::items::members::Declaration::Attach {
                target, methods, ..
            } = &member.declaration
            {
                let receiver = emit.value(emit.node(*target))?;
                let list = emit.member_list(n, methods)?;
                return emit.declaration_op(
                    n,
                    DeclarationOp::member(emit.resolved, member),
                    vec![receiver, list],
                );
            }
            if let crate::items::members::Declaration::Splice(operand) = member.declaration {
                return emit.value(emit.node(operand));
            }
            let args = member
                .name
                .iter()
                .chain(member.choice_operands())
                .chain(&member.fields)
                .chain(match &member.declaration {
                    crate::items::members::Declaration::Constant { operand, .. }
                    | crate::items::members::Declaration::Forwarded {
                        operand: Some(operand),
                        ..
                    } => Some(operand),
                    _ => None,
                })
                .map(|&at| emit.value(emit.node(at)))
                .collect::<R<_>>()?;
            emit.declaration_op(n, DeclarationOp::member(emit.resolved, member), args)
        })
    }

    pub(super) fn entry_splices(&self, n: Node<'a>) -> Option<Vec<Node<'a>>> {
        if self.fragment_list(n, "macros.fn")
            || self.fragment_list(n, "macros.field")
            || self.fragment_list(n, "macros.variant")
            || self.fragment_list(n, "macros.arm")
        {
            crate::templates::entry_splices(n)
        } else {
            None
        }
    }

    pub(super) fn join_entries<T>(
        &mut self,
        n: Node<'a>,
        entries: impl IntoIterator<Item = T>,
        mut emit: impl FnMut(&mut Self, T) -> R<t::Expr>,
    ) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "expected a macro computation");
        };
        let mut result = None;
        for entry in entries {
            let single = emit(self, entry)?;
            result = Some(match result {
                None => single,
                Some(left) => {
                    run.repetition.get_or_init(|| n.index());
                    self.fragments(n, single.ty, APPEND, vec![left, single])
                }
            });
        }
        match result {
            Some(items) => Ok(items),
            None => self.empty_fragments(n),
        }
    }

    pub(super) fn parameter_list(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "parameter outside macro computation");
        };
        self.join_entries(n, n.children().filter(|v| !v.is_token()), |emit, entry| {
            let (label, paths) = crate::templates::parameter_fragment(entry)
                .ok_or_else(|| Unsupported::new(entry.index(), "invalid parameter quotation"))?;
            if paths.is_empty() && emit.fragment_list(label, "macros.generic") {
                return emit.value(label);
            }
            let mut bounds = Vec::new();
            for path in paths {
                let Some(Def::Item(id)) = emit.def_at(path) else {
                    return unsupported(path, "unresolved parameter bound");
                };
                bounds.push(id);
            }
            let op = DeclarationOp::Parameter {
                site: format!("{}::$parameter{}", run.path, entry.index()).into(),
                bounds,
            };
            run.parameters.borrow_mut().push(op.clone());
            let label = emit.value(label)?;
            emit.declaration_op(entry, op, vec![label])
        })
    }

    pub(super) fn initializer_list(&mut self, n: Node<'a>) -> R<t::Expr> {
        use crate::templates::initializers::{self, Part};
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "expected a macro computation");
        };
        let ty = self.handle(n)?;
        let mut stack = Vec::new();
        let mut pieces = Vec::new();
        initializers::visit(n, |at, part| pieces.push((at, part)))
            .map_err(|at| Unsupported::new(at.index(), "invalid initializer operand"))?;
        for (at, part) in pieces {
            let op = match part {
                Part::Empty => {
                    stack.push(self.empty_fragments(at)?);
                    continue;
                }
                Part::Expression => {
                    stack.push(self.staged(at, Form::Run(run), true)?);
                    continue;
                }
                Part::Receiver => {
                    let Some(Def::Local(receiver)) = self.def_of_path(at) else {
                        return unsupported(at, "expected a bound receiver");
                    };
                    let Some(&local) = self.local_index.get(&receiver.decl) else {
                        return unsupported(at, "receiver is outside the current template");
                    };
                    stack.push(self.handle_use(at, ty, local));
                    continue;
                }
                Part::Hole(_) => {
                    stack.push(self.value(inner(at)?)?);
                    continue;
                }
                Part::Append => {
                    run.repetition.get_or_init(|| at.index());
                    APPEND
                }
                Part::Project | Part::Initialize => {
                    run.declarations.get_or_init(|| at.index());
                    if matches!(part, Part::Project) {
                        DeclarationOp::Project.signature().0
                    } else {
                        DeclarationOp::Initialize.signature().0
                    }
                }
            };
            let right = stack
                .pop()
                .ok_or_else(|| Unsupported::new(at.index(), "missing right operand"))?;
            let left = stack
                .pop()
                .ok_or_else(|| Unsupported::new(at.index(), "missing left operand"))?;
            stack.push(self.fragments(at, ty, op, vec![left, right]));
        }
        if stack.len() != 1 {
            return unsupported(n, "incomplete initializer sequence");
        }
        Ok(stack.pop().unwrap())
    }

    pub(super) fn static_text(&self, n: Node<'_>) -> bool {
        matches!(self.form, Some(Form::Run(_)))
            && self.body.exprs.get(&n.index()).is_some_and(|&ty|
                matches!(self.view.kind(ty), Kind::Std(Std::Static, args)
                    if matches!(self.view.list(args), [target] if self.view.kind(*target) == Kind::Str)))
    }

    pub(super) fn source_text(&self, n: Node<'_>) -> bool {
        matches!(self.form, Some(Form::Run(_)))
            && self
                .body
                .exprs
                .get(&n.index())
                .is_some_and(|&ty| self.view.kind(ty) == Kind::Str)
    }

    pub(super) fn name_value(&self, n: Node<'_>) -> bool {
        self.source_text(n)
            || matches!(self.form, Some(Form::Run(_)))
                && matches!(self.body.exprs.get(&n.index()).map(|&ty| self.view.kind(ty)),
                Some(Kind::Adt(id, _)) if self.resolved.world.lang_item("macros.name") == Some(id))
    }

    fn name_type(&mut self, at: Node<'_>) -> R<t::TyId> {
        let id = self
            .resolved
            .world
            .lang_item("macros.name")
            .ok_or_else(|| Unsupported::new(at.index(), "missing the macro name type"))?;
        let path = self.path(item_path(self.resolved, self.sigs, id));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: vec![],
            indices: vec![],
        }))
    }

    pub(super) fn name_op(
        &mut self,
        n: Node<'a>,
        op: NameOp,
        operands: &[Node<'a>],
    ) -> R<t::ExprKind> {
        let args = operands
            .iter()
            .map(|&arg| self.value(arg))
            .collect::<R<Vec<_>>>()?;
        self.name_call(n, op, args)
    }

    pub(super) fn name_call(
        &mut self,
        n: Node<'a>,
        op: NameOp,
        args: Vec<t::Expr>,
    ) -> R<t::ExprKind> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "a name operation outside macro evaluation");
        };
        let name = match op {
            NameOp::Literal(_) => format!("{}::$name{}", run.path, n.index()),
            NameOp::Concat => "$name_concat".into(),
            NameOp::Equal => "$name_eq".into(),
            NameOp::NotEqual => "$name_ne".into(),
            NameOp::ByteLen => "$text_bytes".into(),
            NameOp::ErrorAt => "$error_at".into(),
            NameOp::ErrorAtSubject => "$error_at_subject".into(),
            NameOp::Source => "$source".into(),
            NameOp::Parameters => "$parameters".into(),
            NameOp::ParameterName => "$parameter_name".into(),
            NameOp::FunctionParameters => "$function_parameters".into(),
            NameOp::ParameterMode => "$parameter_mode".into(),
            NameOp::ModeEqual(eq) => format!("$mode_eq_{eq}"),
            NameOp::FunctionName => "$function_name".into(),
            NameOp::Subject => "$subject_name".into(),
            NameOp::AsStruct => "$subject_struct".into(),
            NameOp::AsEnum => "$subject_enum".into(),
            NameOp::RecordFields(false) => "$record_fields".into(),
            NameOp::RecordFields(true) => "$discardable_record_fields".into(),
            NameOp::RecordName => "$record_name".into(),
            NameOp::Field => "$field_name".into(),
            NameOp::GetAttribute(item) => format!("$get_attribute{}", item.0),
            NameOp::HasAttribute(item) => format!("$has_attribute{}", item.0),
            NameOp::Variable => "$variable_new".into(),
            NameOp::BindVariant => "$variant_bind".into(),
            NameOp::Payloads => "$variant_payloads".into(),
        };
        run.names.borrow_mut().push((name.clone(), op, n.index()));
        Ok(t::ExprKind::Call {
            callee: t::Callee {
                item: self.path(name),
                outputs: vec![],
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: vec![],
            },
            args,
            needs: vec![],
        })
    }

    /// Calls bind like ordinary methods. The private evaluator passes a
    /// copy of the immutable handle instead of borrowing caller memory.
    pub(super) fn collected_method(
        &mut self,
        n: Node<'a>,
        receiver: Node<'a>,
        sig: &FnSig,
    ) -> R<Option<t::ExprKind>> {
        let Some(Form::Run(run)) = self.form else {
            return Ok(None);
        };
        let world = &self.resolved.world;
        if let Some(Kind::Adt(id, _)) = sig.self_ty.map(|t| self.view.kind(t))
            && let file = world.file(sig.file)
            && world.in_std(file.module)
            && let Some(tag) =
                proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text)
        {
            // Foundation implements the same checked join used by the
            // standard operators. It must also work without std::ops.
            if tag == "macros.fragments.joined" && world.is_lang(id, "macros.fragments") {
                let args: Vec<_> = n
                    .child(K::Args)
                    .into_iter()
                    .flat_map(|args| args.children())
                    .filter(|arg| !arg.is_token())
                    .collect();
                let [rhs] = args.as_slice() else {
                    return unsupported(n, "expected one fragment sequence");
                };
                run.repetition.get_or_init(|| n.index());
                let ty = self.handle(n)?;
                let left = self.value(receiver)?;
                let right = self.value(*rhs)?;
                return Ok(Some(self.fragments(n, ty, APPEND, vec![left, right]).kind));
            }
            let op = match tag.as_str() {
                "macros.variant.bind" if world.is_lang(id, "macros.variant") => {
                    Some(NameOp::BindVariant)
                }
                "macros.decl.as_struct" if world.is_lang(id, "macros.decl") => {
                    Some(NameOp::AsStruct)
                }
                "macros.decl.as_enum" if world.is_lang(id, "macros.decl") => Some(NameOp::AsEnum),
                _ => None,
            };
            if let Some(op) = op {
                return self.name_op(n, op, &[receiver]).map(Some);
            }
        }
        if integer_primitive(self.resolved, self.sigs, sig)
            || library_method(self.resolved, self.sigs, sig)
        {
            return Ok(None);
        }
        if !matches!(sig.self_ty.map(|ty| self.view.kind(ty)), Some(Kind::Adt(id,_))
            if world.lang_item("macros.const_array") == Some(id))
        {
            return unsupported(n, "a method unavailable during macro evaluation");
        }
        let file = world.file(sig.file);
        if !world.in_std(file.module)
            || !matches!(sig.receiver, Some((Mode::Shr, _)))
            || !sig.needs.is_empty()
            || sig.logic
        {
            return unsupported(n, "expected a standard method of a compile-time array");
        }
        let method = file.parsed.tree.node(sig.node);
        let op = match proverb_resolve::lang_attr(method, &file.text).as_deref() {
            Some("macros.const_array.len") => ArrayMethod::Len,
            Some("macros.const_array.rev") => ArrayMethod::Rev,
            Some("macros.const_array.is_empty") => ArrayMethod::IsEmpty,
            Some("macros.const_array.get") => array_get(self.resolved, self.sigs, n)?,
            _ => return unsupported(n, "unknown operation on a compile-time array"),
        };
        let mut args = vec![self.value(receiver)?];
        if let Some(list) = n.child(K::Args) {
            for arg in list.children().filter(|c| !c.is_token()) {
                args.push(self.value(arg)?);
            }
        }
        if args.len() != 1 + usize::from(matches!(op, ArrayMethod::Get { .. })) {
            return unsupported(n, "wrong number of arguments to an array operation");
        }
        Ok(Some(self.array_call(run, n, receiver, op, args)?))
    }

    pub(super) fn check_guest_projection(&self, n: Node<'_>) -> R<()> {
        let refused = || {
            Unsupported::new(
                n.index(),
                "an index accessor without an exact element projection",
            )
        };
        let call = self.body.calls.get(&n.index()).ok_or_else(refused)?;
        let Some(CallImpl::Impl { id, .. }) = call.impls.as_deref().and_then(|refs| refs.first())
        else {
            return Err(refused());
        };
        let imp = &self.sigs.impls[id.0 as usize];
        let member = &self.sigs.fns[call.function.0 as usize];
        let Some((Def::Item(interface), _)) = &imp.interface else {
            return Err(refused());
        };
        let world = &self.resolved.world;
        if member.trait_owner != Some(*interface)
            || world.std_item("ops", "Index") != Some(*interface)
            || !world.in_std(world.file(imp.file).module)
        {
            return Err(refused());
        }
        let method = imp
            .methods
            .iter()
            .copied()
            .find(|id| self.sigs.fns[id.0 as usize].name == member.name)
            .ok_or_else(refused)?;
        let f = &self.sigs.fns[method.0 as usize];
        let foreign = crate::foreign::Values::new(crate::Reader::new(self.resolved), self.sigs);
        let cx = crate::body_context(
            crate::items::Reader::new(self.resolved),
            self.sigs,
            &foreign,
            true,
        );
        let checked = crate::check::check_body(&cx, f);
        if checked.diags.iter().any(|(_, d)| !d.code.is_warning()) {
            return Err(refused());
        }
        let body = checked.body.as_ref().ok_or_else(refused)?;
        let (tree, _) =
            super::function(self.resolved, self.sigs, method, Some(body)).map_err(|_| refused())?;
        if !matches!(&tree.kind,t::DeclKind::Fn(fun) if t::projection::element(fun)) {
            return Err(refused());
        }
        Ok(())
    }

    pub(super) fn guest_index(&self, n: Node<'_>) -> bool {
        matches!(self.form, Some(Form::Run(_)))
            && matches!(
            crate::check::first_expr(n).and_then(|base| self.body.exprs.get(&base.index())).map(|&ty| self.view.kind(ty)),
            Some(Kind::Adt(id, _)) if self.resolved.world.is_lang(id, "macros.const_array"))
    }

    pub(super) fn array_call(
        &mut self,
        run: &Run<'_>,
        n: Node<'a>,
        receiver: Node<'a>,
        op: ArrayMethod,
        args: Vec<t::Expr>,
    ) -> R<t::ExprKind> {
        // Distinct scalar types require distinct private signatures.
        // All Expr<T> share one erased representation even across helpers.
        let t::Ty::Adt { args: parts, .. } = &self.tys[args[0].ty.0 as usize] else {
            return unsupported(n, "expected a collected sequence");
        };
        let [part] = parts.as_slice() else {
            return unsupported(n, "expected a single element type");
        };
        let name = match &self.tys[part.0 as usize] {
            t::Ty::Adt { .. } => op.name().to_owned(),
            t::Ty::Int(i) => format!("{}_{i:?}", op.name()),
            t::Ty::Bool => format!("{}_bool", op.name()),
            t::Ty::Char => format!("{}_char", op.name()),
            _ => return unsupported(n, "unsupported collected element"),
        };
        let mut arrays = run.arrays.borrow_mut();
        if !arrays.iter().any(|t| t.name == name) {
            arrays.push(ArrayCall {
                name: name.clone(),
                method: op,
                at: n.index(),
                receiver: receiver.index(),
            });
        }
        Ok(t::ExprKind::Call {
            callee: t::Callee {
                item: self.path(name),
                outputs: vec![],
                types: vec![],
                logical: vec![],
                impls: vec![],
                agree: vec![],
            },
            args,
            needs: vec![],
        })
    }

    /// The iterator local owns a copy of an immutable argument pack.
    /// A step is `get({ let old = it; it = tail(it); old }, 0)`. Both
    /// supplied operations take values. The ordinary checked loop still
    /// controls breaks, returns, patterns and the exhaustion branch.
    pub(super) fn collected_step(
        &mut self,
        head: Node<'a>,
        at: Node<'a>,
        place: &t::Expr,
    ) -> R<Option<t::ExprKind>> {
        let Some(Form::Run(run)) = self.form else {
            return Ok(None);
        };
        let Some(&ty) = self.body.exprs.get(&head.index()) else {
            return unsupported(head, "a loop without a known argument pack");
        };
        if !matches!(self.view.kind(ty), Kind::Adt(id, _)
            if self.resolved.world.lang_item("macros.const_array") == Some(id))
        {
            return unsupported(head, "expected a compile-time array as the loop head");
        }
        let old = self.declare(head, "$remaining", place.ty, false);
        let read = |p| t::ExprKind::Use {
            place: Box::new(p),
            mode: t::UseMode::Copy,
        };
        let current = self.node_expr(at, place.ty, read(place.clone()));
        let advance = self.array_call(run, head, head, ArrayMethod::Tail, vec![current.clone()])?;
        let advance = self.node_expr(at, place.ty, advance);
        let unit = self.intern(t::Ty::Tuple(vec![]));
        let assign = self.node_expr(
            at,
            unit,
            t::ExprKind::Assign {
                place: Box::new(place.clone()),
                value: Box::new(advance),
            },
        );
        let saved = self.node_expr(at, place.ty, t::ExprKind::Local(old));
        let block = t::Block {
            node: t::NodeId(at.index()),
            ty: place.ty,
            stmts: vec![
                t::Stmt::Let {
                    pat: t::Pat {
                        node: t::NodeId(head.index()),
                        ty: place.ty,
                        kind: t::PatKind::Bind {
                            local: old,
                            mode: t::BindMode::ByValue,
                            sub: None,
                        },
                    },
                    init: Some(current),
                    els: None,
                    name: None,
                },
                t::Stmt::Expr(assign),
            ],
            tail: Some(Box::new(self.node_expr(at, place.ty, read(saved)))),
        };
        let array = self.node_expr(at, place.ty, t::ExprKind::Block(block));
        let index = self.intern(t::Ty::Int(t::IntTy::Usize));
        let zero = self.node_expr(at, index, t::ExprKind::Lit(t::Lit::Int("0".into())));
        let get = array_get(self.resolved, self.sigs, at)?;
        Ok(Some(self.array_call(
            run,
            at,
            head,
            get,
            vec![array, zero],
        )?))
    }

    fn fragments(&mut self, at: Node<'a>, ty: t::TyId, op: &str, args: Vec<t::Expr>) -> t::Expr {
        let item = self.path(op.to_owned());
        self.node_expr(
            at,
            ty,
            t::ExprKind::Call {
                callee: t::Callee {
                    item,
                    outputs: vec![],
                    types: vec![],
                    logical: vec![],
                    impls: vec![],
                    agree: vec![],
                },
                args,
                needs: vec![],
            },
        )
    }

    /// The two total operators on Fragments have checked model laws in std.
    /// The private program stores a pair of handles for a join. It has
    /// no representation for the logical list in the library proof.
    pub(super) fn fragment_operator(
        &mut self,
        n: Node<'a>,
        lhs: Node<'a>,
        rhs: Node<'a>,
        assign: bool,
    ) -> R<Option<t::ExprKind>> {
        let Some(Form::Run(run)) = self.form else {
            return Ok(None);
        };
        let world = &self.resolved.world;
        let Some(Kind::Adt(item, _)) = self
            .body
            .exprs
            .get(&lhs.index())
            .map(|&t| self.view.kind(t))
        else {
            return Ok(None);
        };
        if world.lang_item("macros.fragments") != Some(item) {
            return Ok(None);
        }
        let (tr, name) = if assign {
            ("AddAssign", "add_assign")
        } else {
            ("Add", "add")
        };
        let selected = self
            .body
            .calls
            .get(&n.index())
            .map(|call| &self.sigs.fns[call.function.0 as usize]);
        if !selected.is_some_and(|f| {
            f.name == name && f.trait_owner.is_some() && f.trait_owner == world.std_item("ops", tr)
        }) {
            return unsupported(n, "expected the standard sequence operator");
        }
        run.repetition.get_or_init(|| n.index());
        let ty = self.handle(n)?;
        let (place, left) = if assign {
            let place = self.expr(lhs)?;
            if !matches!(place.kind, t::ExprKind::Local(_)) {
                return unsupported(lhs, "append to a local fragment sequence");
            }
            let base = self.node_expr(
                n,
                ty,
                t::ExprKind::Use {
                    place: Box::new(place.clone()),
                    mode: t::UseMode::Copy,
                },
            );
            (Some(place), base)
        } else {
            (None, self.value(lhs)?)
        };
        let right = self.value(rhs)?;
        let result = self.fragments(n, ty, APPEND, vec![left, right]);
        Ok(Some(if let Some(place) = place {
            t::ExprKind::Assign {
                place: Box::new(place),
                value: Box::new(result),
            }
        } else {
            result.kind
        }))
    }

    pub(super) fn empty_fragments(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(n, "a statement fill outside a macro computation");
        };
        run.repetition.get_or_init(|| n.index());
        let ty = self.handle(n)?;
        Ok(self.fragments(n, ty, EMPTY, vec![]))
    }

    /// Start an empty sequence, execute one checked loop, return the
    /// sequence. The repetition never evaluates a runtime expression.
    pub(super) fn repeat_statements(
        &mut self,
        n: Node<'a>,
        pattern: Node<'a>,
        head: Node<'a>,
        template: Node<'a>,
    ) -> R<t::ExprKind> {
        let init = self.empty_fragments(n)?;
        let ty = init.ty;
        let unit = self.intern(t::Ty::Tuple(vec![]));
        let local = self.declare(n, "$fragments", ty, true);
        let start = t::Stmt::Let {
            pat: t::Pat {
                node: t::NodeId(n.index()),
                ty,
                kind: t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                },
            },
            init: Some(init),
            els: None,
            name: None,
        };
        let kind = self.for_loop(
            n,
            pattern,
            head,
            ForBody::Fill {
                template,
                local,
                ty,
            },
        )?;
        let step = self.node_expr(n, unit, kind);
        let place = self.node_expr(n, ty, t::ExprKind::Local(local));
        // The accumulator holds an Expr<()> handle. Its final read
        // copies the handle just as an append does. Runtime moves are
        // checked independently in the placed blocks.
        let result = self.node_expr(
            n,
            ty,
            t::ExprKind::Use {
                place: Box::new(place),
                mode: t::UseMode::Copy,
            },
        );
        Ok(t::ExprKind::Block(t::Block {
            node: t::NodeId(n.index()),
            ty,
            stmts: vec![start, t::Stmt::Expr(step)],
            tail: Some(Box::new(result)),
        }))
    }

    // Called only after the loop pattern's locals have been declared.
    pub(super) fn append_statements(
        &mut self,
        template: Node<'a>,
        local: t::LocalId,
        ty: t::TyId,
    ) -> R<t::Block> {
        let place = self.node_expr(template, ty, t::ExprKind::Local(local));
        let old = self.node_expr(
            template,
            ty,
            t::ExprKind::Use {
                place: Box::new(place.clone()),
                mode: t::UseMode::Copy,
            },
        );
        let block = self.value(template)?;
        let next = self.fragments(template, ty, APPEND, vec![old, block]);
        let unit = self.intern(t::Ty::Tuple(vec![]));
        let assign = self.node_expr(
            template,
            unit,
            t::ExprKind::Assign {
                place: Box::new(place),
                value: Box::new(next),
            },
        );
        Ok(t::Block {
            node: t::NodeId(template.index()),
            ty: unit,
            stmts: vec![t::Stmt::Expr(assign)],
            tail: None,
        })
    }

    pub(super) fn hidden_indices(
        &mut self,
        at: Node<'_>,
        f: &FnSig,
        params: &mut Vec<t::Param>,
    ) -> R<()> {
        if let Some(Form::Run(run)) = self.form
            && !run.source.entry
            && !f.generics.is_empty()
        {
            let ty = self.handle(at)?;
            let mut hidden = Vec::new();
            for g in &f.generics {
                hidden.push(self.arg(self.node(g.decl), ty));
            }
            params.extend_from_slice(&hidden);
            if run.inputs.set(hidden).is_err() {
                return unsupported(at, "duplicate type arguments for a code helper");
            }
        }
        Ok(())
    }

    /// Quoted types and inferred helper arguments share one typed
    /// constructor representation. Only calls require dictionaries.
    fn type_index(&mut self, run: &Run<'_>, n: Node<'a>, arg: usize, ty: Ty) -> R<t::Expr> {
        let handle = self.handle(n)?;
        run.shapes.borrow_mut().push((n.index(), arg, ty));
        Ok(self.fragments(
            n,
            handle,
            &run.shape(n.index(), arg),
            run.captures(n.index()),
        ))
    }

    pub(super) fn type_quote(&mut self, quote: Node<'a>, operand: Node<'a>) -> R<t::Expr> {
        let Some(Form::Run(run)) = self.form else {
            return unsupported(quote, "type outside macro evaluation");
        };
        let Some(&ty) = self.body.exprs.get(&operand.index()) else {
            return unsupported(operand, "missing checked type template");
        };
        self.type_index(run, quote, 0, ty)
    }

    pub(super) fn helper_indices(
        &mut self,
        n: Node<'a>,
        args: &mut Vec<t::Expr>,
        mut records: Vec<(usize, t::Expr)>,
    ) -> R<()> {
        let Some(Form::Run(run)) = self.form else {
            return Ok(());
        };
        let Some(call) = self.body.calls.get(&n.index()) else {
            return unsupported(n, "missing type arguments for a helper");
        };
        if call.arguments.is_empty() {
            return Ok(());
        }
        for (i, &arg) in call.arguments.iter().enumerate() {
            if let Some(pos) = records.iter().position(|(slot, _)| *slot == i) {
                args.push(records.swap_remove(pos).1);
            } else {
                args.push(self.type_index(run, n, i, arg)?);
            }
        }
        if !records.is_empty() {
            return unsupported(n, "unmatched generated subject index");
        }
        Ok(())
    }

    /// An empty sequence or a template containing only statement-list splices
    /// introduces no bindings or runtime statements. Join its checked
    /// operands in the private program instead of nesting a fresh block
    /// for every call to a helper like `pair(a, b)`. Other templates
    /// still go through ordinary typed placement, including every fill.
    fn sequence_only(&self, n: Node<'a>, q: &Template) -> bool {
        if q.outer.is_some() || q.splices.len() > 2 {
            return false;
        }
        if q.splices.is_empty() && crate::templates::empty_quote(n) {
            return true;
        }
        let Some(block) = n.child(K::Block).filter(|b| b.child(K::LBrace).is_none()) else {
            return false;
        };
        let mut holes = q.splices.iter();
        for stmt in block.children().filter(|c| !c.is_token()) {
            let Some(hole) = stmt.child(K::Splice) else {
                return false;
            };
            if stmt.kind() != K::ExprStmt || holes.next() != Some(&hole.index()) {
                return false;
            }
            let Ok(part) = inner(hole) else { return false };
            if !matches!(self.body.exprs.get(&part.index()).map(|&t| self.view.kind(t)),
                Some(Kind::Adt(id, _)) if self.resolved.world.lang_item("macros.fragments") == Some(id))
            {
                return false;
            }
        }
        holes.next().is_none()
    }

    pub(super) fn variable_splice(&self, n: Node<'_>) -> bool {
        self.splice_of(n, "macros.var")
    }

    pub(super) fn witnessed_splice(&self, n: Node<'_>) -> bool {
        n.kind() == K::Splice
            && matches!(self.form, Some(Form::Quote(_)))
            && inner(n)
                .ok()
                .and_then(|code| self.body.exprs.get(&code.index()))
                .is_some_and(|&ty| {
                    crate::items::members::expression_scope(&self.resolved.world, &self.view, ty)
                        .is_some()
                })
    }

    pub(super) fn splice_of(&self, n: Node<'_>, lang: &str) -> bool {
        matches!(self.form, Some(Form::Quote(_)))
            && n.kind() == K::Splice
            && matches!(inner(n).ok().and_then(|code| self.body.exprs.get(&code.index()))
                .map(|&t| self.view.kind(t)),
                Some(Kind::Adt(id, _)) if self.resolved.world.lang_item(lang) == Some(id))
    }

    pub(super) fn staged(&mut self, n: Node<'a>, form: Form<'_>, as_value: bool) -> R<t::Expr> {
        let ty = if n.kind() == K::FieldInit {
            self.handle(n)?
        } else {
            self.expr_ty(n)?
        };
        let expr = |kind| t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Runtime,
            kind,
        };
        let kind = match form {
            Form::Shared => return unsupported(n, "a template in a shared function"),
            Form::Run(run) => {
                let Some(q) = run.source.templates.iter().find(|q| q.node == n.index()) else {
                    return unsupported(n, "a splice outside a template");
                };
                if self.sequence_only(n, q) {
                    let Some(&first) = q.splices.first() else {
                        return self.empty_fragments(n);
                    };
                    let left = self.value(inner(self.node(first))?)?;
                    let Some(&second) = q.splices.get(1) else {
                        return Ok(left);
                    };
                    let right = self.value(inner(self.node(second))?)?;
                    run.repetition.get_or_init(|| n.index());
                    return Ok(self.fragments(n, ty, APPEND, vec![left, right]));
                }
                run.staged_quotes.borrow_mut().insert(q.node);
                let item = self.path(name(run.path, q));
                let mut args = run.captures(n.index());
                if let Some(fields) = run.fields.get(&q.node) {
                    for field in fields {
                        let at = self.node(field.operand);
                        let value = self.value(at)?;
                        args.push(if let Some(subject) = field.descriptor {
                            self.field_requirement(
                                at,
                                value,
                                Some(subject),
                                WitnessBounds::default(),
                                None,
                            )?
                        } else {
                            value
                        });
                    }
                }
                for &index in &q.splices {
                    let operand = self.node(index);
                    args.push(match operand.kind() {
                        K::SelfLower => {
                            let op = if operand.parent().is_some_and(|p| p.kind() == K::SelfParam) {
                                DeclarationOp::Receiver
                            } else {
                                DeclarationOp::FragmentReceiver
                            };
                            self.declaration_op(operand, op, vec![])?
                        }
                        K::Ident => {
                            let label = self.name_call(
                                operand,
                                NameOp::Literal(operand.text(self.text).into()),
                                vec![],
                            )?;
                            let ty = self.name_type(operand)?;
                            let name = self.node_expr(operand, ty, label);
                            let bind = self.name_call(operand, NameOp::Variable, vec![name])?;
                            let handle = self.handle(operand)?;
                            self.node_expr(operand, handle, bind)
                        }
                        _ => self.value(inner(operand)?)?,
                    });
                }
                t::ExprKind::Call {
                    callee: t::Callee {
                        item,
                        outputs: vec![],
                        types: vec![],
                        logical: vec![],
                        impls: vec![],
                        agree: vec![],
                    },
                    args,
                    needs: vec![],
                }
            }
            Form::Quote(q) => {
                let Some(i) = q.splices.iter().position(|&at| at == n.index()) else {
                    return unsupported(n, "a nested template");
                };
                let local = expr(t::ExprKind::Local(t::LocalId(i as u32)));
                // An expression splice supplies its own use mode. A
                // variable hole supplies a local place, read as usual.
                if self.constructor_term(ty) && self.splice_of(n, "macros.expr") {
                    return Ok(t::Expr {
                        role: t::Role::Term,
                        ..local
                    });
                }
                if self.tys[ty.0 as usize] == t::Ty::Prop && self.splice_of(n, "macros.expr") {
                    return Ok(t::Expr {
                        role: t::Role::Prop,
                        ..local
                    });
                }
                if !as_value && self.splice_of(n, "macros.variant") {
                    return Ok(local);
                }
                let payload = self.splice_of(n, "macros.payload");
                let variable = self.variable_splice(n) || payload;
                // Borrowing the bound place does not read a value.
                // Placement verifies the expected type against the live binding.
                if payload
                    && as_value
                    && !self
                        .body
                        .exprs
                        .get(&n.index())
                        .is_some_and(|&t| self.is_copy(t))
                {
                    return unsupported(n, "a shared variant payload read requires Copy");
                }
                if (variable || self.splice_of(n, "macros.expr"))
                    && matches!(self.tys[ty.0 as usize], t::Ty::Proof(_))
                {
                    return Ok(t::Expr {
                        role: t::Role::Proof,
                        ..local
                    });
                }
                if variable && !as_value {
                    return Ok(local);
                }
                let copy = variable
                    && self
                        .body
                        .exprs
                        .get(&n.index())
                        .is_some_and(|&t| self.is_copy(t));
                t::ExprKind::Use {
                    place: Box::new(local),
                    mode: if copy {
                        t::UseMode::Copy
                    } else {
                        t::UseMode::Move
                    },
                }
            }
        };
        Ok(expr(kind))
    }

    fn arg(&mut self, n: Node<'_>, ty: t::TyId) -> t::Param {
        let local = self.declare(n, &format!("$arg{}", self.locals.len()), ty, false);
        t::Param {
            local,
            ty,
            mode: t::Mode::Val,
        }
    }

    fn synthetic(
        mut self,
        path: String,
        at: u32,
        type_params: Vec<t::TyParam>,
        params: Vec<t::Param>,
        ret: t::TyId,
        tail: Option<t::Expr>,
    ) -> t::TypedDecl {
        let path = self.path(path);
        let file = self.file;
        let kind = t::FnDecl {
            opaque: vec![],
            passed_on: vec![],
            wheres: vec![],
            type_params,
            generic: vec![],
            params,
            needs: vec![],
            ret,
            ret_mode: t::Mode::Val,
            ret_places: vec![],
            result: None,
            result_parts: vec![],
            logical_results: vec![],
            gives: vec![],
            decreases: None,
            decidable: None,
            attrs: t::FnAttrs::default(),
            locals: std::mem::take(&mut self.locals),
            unwritten: vec![],
            body: tail.map(|e| t::Block {
                node: t::NodeId(at),
                ty: ret,
                stmts: vec![],
                tail: Some(Box::new(e)),
            }),
        };
        self.finish(path, file, at, t::DeclKind::Fn(kind))
    }
}

/// One export can offer the next one a checked private executable. The
/// backend must validate its target and the complete typed closure on read.
/// This is never populated from the project cache.
#[derive(Clone, Default)]
pub struct LocalImage {
    pub(crate) previous: Option<bytes::Bytes>,
    pub(crate) outcome: std::sync::OnceLock<LocalUse>,
}

#[derive(Clone)]
pub(crate) enum LocalUse {
    Reused,
    Compiled(bytes::Bytes),
}

impl LocalImage {
    pub fn previous(&self) -> Option<&[u8]> {
        self.previous.as_deref()
    }

    pub fn reused(&self) {
        let _ = self.outcome.set(LocalUse::Reused);
    }

    pub fn offer(&self, image: Vec<u8>) {
        // Limit retention by the shared prefix, independently of the
        // lifetime of any client or of the size of its private program.
        if image.len() <= 1024 * 1024 {
            let _ = self.outcome.set(LocalUse::Compiled(image.into()));
        }
    }
}

pub(crate) struct Prepared {
    pub run: Expand,
    pub witnesses: std::collections::HashSet<String>,
    pub projector: Option<Projector>,
    pub readers: std::collections::HashSet<String>,
    pub subject_readers: std::collections::HashSet<String>,
    pub field_readers: std::collections::HashSet<String>,
    pub attribute_readers: std::collections::HashSet<String>,
}

impl Program {
    pub fn local_image(&self) -> Option<&LocalImage> {
        self.local.as_ref()
    }

    pub fn toolchain_image(&self) -> Option<&[u8]> {
        self.toolchain_image.as_deref()
    }

    /// Include the same checked layout on both runtime and guest paths.
    pub(crate) fn include_result(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        index: usize,
    ) -> R<()> {
        if let Some(record) = crate::templates::ordinary::result_record(resolved, sigs, index) {
            self.include_record(resolved, sigs, record)?;
        }
        Ok(())
    }

    fn include_record(&mut self, resolved: &Resolved, sigs: &Sigs, record: ItemId) -> R<()> {
        if self.register_record(sigs, record) {
            let option = resolved.world.lang_item("option");
            for id in
                crate::templates::record_dependencies(sigs, option, record).ok_or_else(|| {
                    Unsupported::new(resolved.world.item(record).node, "unsupported record input")
                })?
            {
                self.literal_record(resolved, sigs, id)?;
            }
            self.guest_layout(resolved, sigs, record)?;
        }
        Ok(())
    }

    pub(crate) fn include_calls(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        ids: impl Iterator<Item = FnId>,
    ) {
        for id in ids {
            let index = id.0 as usize;
            if integer_primitive(resolved, sigs, &sigs.fns[index])
                || library_method(resolved, sigs, &sigs.fns[index])
            {
                self.library_calls.insert(index);
            }
        }
    }

    // An ADT carries a reference to its destructor even when no written
    // expression calls it. Export that dependency through the same checking
    // path as explicit calls, including for layouts discovered transitively.
    fn register_record(&mut self, sigs: &Sigs, item: ItemId) -> bool {
        if !self.records.insert(item) {
            return false;
        }
        if let Some(id) = super::drop_method(sigs, item) {
            self.library_calls.insert(id.0 as usize);
        }
        true
    }

    // A method can require evidence through the bounds of its trait's
    // associated types even if its body never names that trait.
    fn include_interface(&mut self, resolved: &Resolved, sigs: &Sigs, interface: ItemId) -> R<()> {
        if !self.callback_traits.insert(interface) {
            return Ok(());
        }
        let tr = &sigs.traits[&interface];
        self.runs.push(emit_trait(resolved, sigs, interface)?);
        self.library_calls
            .extend(tr.methods.iter().map(|m| m.0 as usize));
        for requirement in tr
            .associated
            .iter()
            .flat_map(|a| &a.bounds)
            .chain(&tr.bounds)
        {
            self.include_interface(resolved, sigs, requirement.interface)?;
        }
        Ok(())
    }

    /// Export the checked bodies of demanded library methods alongside
    /// the signatures and contracts of the primitives they use.
    pub(crate) fn include_primitives(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
    ) -> Result<(), Rejection> {
        std::mem::take(&mut self.subjects).check(resolved, sigs, &self.producers)?;
        if self.library_calls.is_empty() {
            return Ok(());
        }
        let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
        let cx = crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, true);
        let mut pending = std::mem::take(&mut self.library_calls);
        let mut visited = std::collections::BTreeSet::new();
        while let Some(index) = pending.pop_first() {
            if !visited.insert(index) {
                continue;
            }
            let f = &sigs.fns[index];
            if let Some(owner) = f.owner
                && let Some((Def::Item(interface), _)) = sigs.impls[owner.0 as usize].interface
                && Some(interface) == sigs.drop_trait
            {
                self.include_interface(resolved, sigs, interface)
                    .map_err(|err| err.what)?;
                let implementation =
                    emit_impl(resolved, sigs, None, &[], owner).map_err(|err| err.what)?;
                // The borrowed permissions of alternative fields can be
                // combined in a Merged. Its layout tells elaboration how to
                // project a side when checking the derived destructor.
                if let Some(merged) = resolved.world.lang_item("perm.merged")
                    && !self.records.contains(&merged)
                    && implementation
                        .paths
                        .iter()
                        .any(|p| p.as_str() == item_path(resolved, sigs, merged))
                    && self.register_record(sigs, merged)
                {
                    self.runs.push(
                        emit_adt_layout(resolved, sigs, None, merged, false)
                            .map_err(|err| err.what)?,
                    );
                }
                self.runs.push(implementation);
            }
            let operation = array_primitive(resolved, sigs, f).map_err(|err| err.what)?;
            if let Some(op) = operation {
                if matches!(op, ArrayMethod::Get { .. }) {
                    let option = resolved
                        .world
                        .lang_item("option")
                        .ok_or("missing array Option".to_string())?;
                    self.literal_record(resolved, sigs, option)
                        .map_err(|err| err.what)?;
                }
                self.arrays
                    .push((fn_path(resolved, sigs, FnId(index as u32)), op));
            }
            let checked = crate::check::check_body(&cx, f);
            if checked.diags.iter().any(|(_, d)| !d.code.is_warning()) {
                return Err(format!("could not check library operation `{}`", f.name).into());
            }
            // The intrinsic contract can use library logic (for instance,
            // integer powers). Include its checked definitions as well.
            // Follow resolved identities, including recursive references.
            let body = checked.logical.as_ref().or(checked.body.as_ref());
            // The typer records inserted conversions outside its call table.
            let conversion = body
                .filter(|b| !b.to_nat.is_empty())
                .and_then(|_| super::logic::nat_conversion(resolved, sigs));
            let calls = checked.callees.iter().map(|&(_, f)| f);
            for callee in conversion.into_iter().chain(calls) {
                let dependency = callee.0 as usize;
                let target = &sigs.fns[dependency];
                if (target.logic
                    || library_method(resolved, sigs, target)
                    || array_primitive(resolved, sigs, target)
                        .map_err(|err| err.what)?
                        .is_some()
                    || integer_primitive(resolved, sigs, target))
                    && resolved
                        .world
                        .in_std(resolved.world.file(target.file).module)
                    && !visited.contains(&dependency)
                {
                    pending.insert(dependency);
                }
            }
            let (mut tree, _) = super::function(resolved, sigs, FnId(index as u32), body)
                .map_err(|err| format!("{}: {}", f.name, err.what))?;
            if operation.is_some() {
                // As for synthetic get/len, the guest supplies the body.
                // Core receives the signature, not a runtime intrinsic.
                let t::DeclKind::Fn(fun) = &mut tree.kind else {
                    return Err("expected an array operation".to_string().into());
                };
                fun.attrs.lang = None;
            }
            self.runs.push(tree);
            pending.append(&mut self.library_calls);
        }
        Ok(())
    }

    // Only data declarations used on the evaluation side are needed.
    // Their declared field types may name further Literal declarations,
    // including payloads of variants that this execution never builds.
    fn literal_record(&mut self, resolved: &Resolved, sigs: &Sigs, item: ItemId) -> R<()> {
        let Some(adt) = sigs.adts.get(&item) else {
            return Ok(());
        };
        if (!adt.literal && !crate::templates::guest_record(resolved, item))
            || !self.register_record(sigs, item)
        {
            return Ok(());
        }
        let mut pending: Vec<_> = adt
            .fields
            .iter()
            .map(|f| f.ty)
            .chain(adt.variants.iter().flat_map(|v| v.payload.iter().copied()))
            .collect();
        while let Some(ty) = pending.pop() {
            match sigs.interner.global_kind(ty) {
                Kind::Adt(key, args) => {
                    self.literal_record(resolved, sigs, key)?;
                    pending.extend(sigs.interner.global_list(args));
                }
                Kind::Tuple(args) => pending.extend(sigs.interner.global_list(args)),
                Kind::Array(ty, _) => pending.push(ty),
                _ => {}
            }
        }
        self.guest_layout(resolved, sigs, item)
    }

    fn guest_layout(&mut self, resolved: &Resolved, sigs: &Sigs, item: ItemId) -> R<()> {
        let layout = super::emit_adt_layout(resolved, sigs, None, item, true)?;
        if let Some(text) = resolved.world.lang_item("macros.name")
            && !self.records.contains(&text)
            && layout
                .paths
                .contains(&item_path(resolved, sigs, text).into())
            && self.register_record(sigs, text)
        {
            self.runs.push(emit_adt(resolved, sigs, None, text)?);
        }
        self.runs.push(layout);
        Ok(())
    }

    /// Follow the checked call graph to the entries that can observe this
    /// input, including recursive helpers and both arms of a choice.
    fn readers_of(&self, reads: impl Fn(&NameOp) -> bool) -> std::collections::HashSet<String> {
        // Typed queries have a distinct operation per resolved key.
        // Independent roots may call disjoint sets of these operations.
        let pending: Vec<_> = self
            .names
            .iter()
            .filter(|(_, op)| reads(op))
            .map(|(source, _)| source.as_str())
            .collect();
        self.callers_of(pending)
    }

    fn callers_of<'a>(&'a self, mut pending: Vec<&'a str>) -> std::collections::HashSet<String> {
        let mut readers = std::collections::HashSet::new();
        if pending.is_empty() {
            return readers;
        }
        let mut callers = std::collections::HashMap::<&str, Vec<&str>>::new();
        for d in &self.runs {
            let own = d.path_of(d.path);
            for path in &d.paths {
                if path != own {
                    callers.entry(path.as_str()).or_default().push(own);
                }
            }
        }
        while let Some(path) = pending.pop() {
            if let Some(users) = callers.remove(path) {
                for user in users {
                    if !readers.contains(user) {
                        readers.insert(user.to_owned());
                        pending.push(user);
                    }
                }
            }
        }
        readers
    }

    pub(crate) fn prepare_with(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        check: Prepare,
    ) -> Result<Prepared, Rejection> {
        self.include_primitives(resolved, sigs)?;
        let readers = self.readers_of(|op| matches!(op, NameOp::Source));
        let subject_readers =
            self.readers_of(|op| matches!(op, NameOp::Subject | NameOp::FunctionName));
        let attribute_readers =
            self.readers_of(|op| matches!(op, NameOp::HasAttribute(_) | NameOp::GetAttribute(_)));
        let field_readers = self.readers_of(|op| matches!(op, NameOp::Field));
        let witnesses = self.callers_of(
            self.declarations
                .iter()
                .filter_map(|op| match op {
                    DeclarationOp::Require(site) if site.expression.is_some() => {
                        Some(site.name.as_ref())
                    }
                    _ => None,
                })
                .collect(),
        );
        let run = check(resolved, sigs.target, self)?;
        Ok(Prepared {
            run,
            witnesses,
            readers,
            subject_readers,
            field_readers,
            attribute_readers,
            projector: self.projector.take(),
        })
    }

    fn record_views(&mut self, resolved: &Resolved, sigs: &Sigs, signature: &FnSig, path: &str) {
        let world = &resolved.world;
        let argument = |ty: Ty, tag: &str| {
            let Kind::Adt(item, args) = sigs.interner.global_kind(ty) else {
                return None;
            };
            let [arg] = sigs.interner.global_list(args) else {
                return None;
            };
            (world.lang_item(tag) == Some(item)).then_some(*arg)
        };
        // Singleton declarations and sequences share the same
        // constructor identities. The caller checks cardinality.
        let output =
            crate::templates::result_payload(world, sigs, signature.ret).unwrap_or(signature.ret);
        let category = match sigs.interner.global_kind(output) {
            Kind::Adt(item, _)
                if world.is_lang(item, "macros.record")
                    || world.is_lang(item, "macros.generated_enum")
                    || world.is_lang(item, "macros.fn") =>
            {
                item
            }
            _ => {
                let Some(tag) = argument(output, "macros.fragments") else {
                    return;
                };
                let Kind::Adt(item, _) = sigs.interner.global_kind(tag) else {
                    return;
                };
                item
            }
        };
        let mut views = signature.params.iter().enumerate().filter_map(|(i, p)| {
            if matches!(sigs.interner.global_kind(p.ty),Kind::Adt(item,_) if world.is_lang(item,"macros.fn")) {
                return Some((i as u32,p.ty));
            }
            ["macros.struct", "macros.enum", "macros.decl"]
                .into_iter()
                .find_map(|tag| argument(p.ty, tag))
                .map(|ty| (i as u32, ty))
        });
        let view = views.next();
        // The current calling convention supplies at most one view.
        if views.next().is_some() {
            return;
        }
        if world.is_lang(category, "macros.fn")
            || world.is_lang(category, "macros.record")
            || world.is_lang(category, "macros.generated_enum")
        {
            self.member_inputs
                .insert(path.to_owned(), view.map(|(index, _)| index));
            return;
        }
        let Some((index, subject)) = view else {
            return;
        };
        if world.is_lang(category, "macros.generic") {
            self.parameter_inputs.insert(path.to_owned(), index);
            return;
        }
        if !world.is_lang(category, "macros.init") {
            return;
        }
        let receivers = signature
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (argument(p.ty, "macros.var") == Some(subject)).then_some((index, i as u32))
            })
            .collect();
        self.initializer_inputs.insert(path.to_owned(), receivers);
    }

    pub(crate) fn add(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        body: &Body,
        id: FnId,
    ) -> R<Option<usize>> {
        let f = &sigs.fns[id.0 as usize];
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let missing = || Unsupported::new(f.node, "missing expression code");
        let mut source = sigs.computation_body(resolved, f).ok_or_else(missing)?;
        let code = sigs.computation(f, decl).ok_or_else(missing)?;
        let mut own = code.signature(f);
        self.include_calls(
            resolved,
            sigs,
            body.calls
                .iter()
                .filter(|(at, _)| !source.in_template(**at))
                .map(|(_, call)| call.function),
        );
        // Declaring entries omit the runtime signature, but still unwrap
        // their own Result at the evaluator boundary.
        let entry = source.entry;
        if entry && matches!(code, crate::templates::Code::Helper) {
            // A declaring entry takes a descriptor directly, like a
            // private helper. It needs no runtime entry signature.
            self.producers.push(id);
            source.entry = false;
        }
        if self.runs.is_empty() {
            let expr = resolved
                .world
                .lang_item("macros.expr")
                .ok_or_else(missing)?;
            self.runs.push(emit_adt(resolved, sigs, None, expr)?);
        }
        // A module entry can finish in the header pass. Its callback
        // method can still be exported later, independently of that call.
        // Include the checked environment wherever the method is checked.
        if let Some(Kind::Adt(record, _)) = f.self_ty.map(|ty| sigs.interner.global_kind(ty))
            && crate::templates::guest_record(resolved, record)
        {
            self.literal_record(resolved, sigs, record)?;
        }
        for witness in callbacks(resolved, sigs, body, &source) {
            if !self.callback_impls.insert(witness) {
                continue;
            }
            let imp = &sigs.impls[witness.0 as usize];
            let Some((Def::Item(interface), _)) = imp.interface else {
                return Err(missing());
            };
            let Kind::Adt(record, _) = sigs.interner.global_kind(imp.self_ty) else {
                return unsupported(decl, "a callback needs a concrete data record");
            };
            let environment = crate::templates::guest_record(resolved, record);
            if !sigs
                .adts
                .get(&record)
                .is_some_and(|adt| adt.literal || environment)
                || !imp.generics.is_empty()
                || !imp.bounds.is_empty()
            {
                return unsupported(decl, "a callback needs a concrete Literal record");
            }
            if environment {
                let mut types = sigs.interner.clone();
                for field in &sigs.adts[&record].fields {
                    let ty = sigs.interner.global_kind(field.ty);
                    if !captured_handle(resolved, ty)
                        && !matches!(ty,Kind::Adt(id,_) if resolved.world.is_lang(id,"macros.name"))
                        && crate::literal(&mut types, sigs, field.ty) != Some(true)
                    {
                        return unsupported(
                            decl,
                            "a callback capture must be a guest handle or Literal value",
                        );
                    }
                }
            }
            self.literal_record(resolved, sigs, record)?;
            self.include_interface(resolved, sigs, interface)?;
            self.runs
                .push(emit_impl(resolved, sigs, None, &[], witness)?);
        }
        if let Some(mode) = resolved.world.lang_item("macros.mode")
            && let Some(func) = resolved.world.lang_item("macros.fn")
            && (sigs.mentions_code_type(&own, func)
                || resolved
                    .world
                    .lang_item("macros.param")
                    .is_some_and(|p| sigs.mentions_code_type(&own, p)))
        {
            self.literal_record(resolved, sigs, mode)?;
        }
        if !self.has_array
            && let Some(array) = resolved.world.lang_item("macros.const_array")
            && (sigs.mentions_code_type(&own, array)
                || [
                    "macros.fn",
                    "macros.struct",
                    "macros.enum",
                    "macros.decl",
                    "macros.record",
                ]
                .iter()
                .any(|tag| {
                    resolved
                        .world
                        .lang_item(tag)
                        .is_some_and(|id| sigs.mentions_code_type(&own, id))
                }))
        {
            self.runs.push(emit_adt(resolved, sigs, None, array)?);
            self.has_array = true;
        }
        if let Some(record) = code.options(resolved, sigs, f, decl) {
            self.include_record(resolved, sigs, record)?;
        }
        let path = fn_path(resolved, sigs, id);
        if !source.entry {
            self.record_views(resolved, sigs, &own, &path);
        }
        if let Kind::Adt(item, _) = sigs.interner.global_kind(own.ret)
            && resolved.world.lang_item("result") == Some(item)
        {
            let error = resolved
                .world
                .lang_item("macros.error")
                .ok_or_else(missing)?;
            for key in [error, item] {
                if !self.records.contains(&key) {
                    self.runs.push(emit_adt(resolved, sigs, None, key)?);
                    self.register_record(sigs, key);
                }
            }
            if entry || resolved.world.record_input(f.file, f.node) {
                let tags = &sigs.adts[&item].variants;
                let tag = |name: &str| {
                    tags.iter()
                        .position(|v| v.name == name && v.payload.len() == 1)
                        .map(|i| i as u32)
                        .ok_or_else(missing)
                };
                self.outcomes.push((path.clone(), tag("Ok")?, tag("Err")?));
            }
        }
        for use_ in &source.evaluation {
            if let Def::Item(id) | Def::Variant(id, _) = use_.def {
                // Local results can be constructed and consumed entirely
                // inside a total computation. They need ordinary enum and
                // payload layouts, but no entry outcome adapter.
                if resolved.world.is_lang(id, "result")
                    || resolved.world.is_lang(id, "macros.error")
                {
                    if self.register_record(sigs, id) {
                        self.runs.push(emit_adt(resolved, sigs, None, id)?);
                    }
                } else {
                    self.literal_record(resolved, sigs, id)?;
                }
            }
        }
        // The reserved parameters bind variables. Computed lengths
        // remain ordinary guest operands, ahead of the body holes.
        for q in &mut source.templates {
            if let Some(site) = sigs.impl_quote(f.file, q.node)
                && let crate::items::generated::MethodBody::Expression {
                    parameters, block, ..
                } = &site.body
            {
                // Include every header slot, even an unused written
                // parameter. Body holes follow in ordinary source order.
                q.splices
                    .retain(|&at| at >= *block || Some(at) == site.result_count);
                q.splices.splice(..0, parameters.iter().map(|p| p.0));
            }
        }
        // Free receiver tokens have checked local types just like
        // receiver parameters. Emit a handle, never the runtime value.
        for q in &mut source.templates {
            for u in &q.generated {
                if matches!(u.def,Def::Local(l) if l.decl==u.at && l.kind==proverb_resolve::LocalKind::SelfValue)
                    && body.locals.contains_key(&u.at)
                    && !q.splices.contains(&u.at)
                {
                    q.splices.push(u.at);
                }
            }
        }
        // A sequence can contain several expressions. Give each its own
        // typed constructor, preserving the resolver's splice identities.
        let mut values = Vec::new();
        for q in &mut source.templates {
            let template = resolved.world.file(f.file).parsed.tree.node(q.node);
            if template.child(K::FieldInit).is_none() {
                continue;
            }
            use crate::templates::initializers::{self, Part};
            initializers::visit(template, |entry, part| {
                if !matches!(part, Part::Expression) {
                    return;
                }
                let Some(rhs) = entry.children().filter(|n| !n.is_token()).nth(1) else {
                    return;
                };
                let mut splices = Vec::new();
                q.splices.retain(|&s| {
                    if (rhs.index()..rhs.end_index()).contains(&s) {
                        splices.push(s);
                        false
                    } else {
                        true
                    }
                });
                values.push(Template {
                    node: entry.index(),
                    splices,
                    generated: vec![],
                    outer: None,
                    bindings: vec![],
                });
            })
            .map_err(|at| Unsupported::new(at.index(), "invalid initializer"))?;
        }
        source.templates.extend(values);
        let fields = field_captures(resolved, sigs, body, f, &mut source)?;
        let scope = Run {
            fields,
            path: &path,
            source: &source,
            ret: own.ret,
            inputs: Default::default(),
            shapes: Default::default(),
            arrays: Default::default(),
            names: Default::default(),
            staged_quotes: Default::default(),
            repetition: Default::default(),
            declarations: Default::default(),
            parameters: Default::default(),
            requirements: Default::default(),
        };
        // The evaluator consumes opaque handles. Keep the checked witnesses
        // alongside their type arguments, outside the executable program.
        if !own.bounds.is_empty() {
            own.to_mut().bounds.clear();
        }
        let mut run = emit_with_form(
            resolved,
            sigs,
            body,
            id,
            &own,
            Some(Form::Run(&scope)),
            None,
        )?
        .0;
        // Expr indices have already been erased to unit by Form::Run.
        // The evaluator cannot observe a type argument. Keep the actual
        // binders only on the template and the caller-facing signature.
        if !f.generics.is_empty() {
            let t::DeclKind::Fn(fun) = &mut run.kind else {
                return unsupported(decl, "expected an expression macro");
            };
            if !fun.wheres.is_empty()
                || !fun.generic.is_empty()
                || fun
                    .type_params
                    .iter()
                    .any(|p| p.r#const || p.default.is_some() || !p.bounds.is_empty())
                || run.tys.iter().any(|ty| matches!(ty, t::Ty::Param(_)))
            {
                return unsupported(decl, "macro computation depends on a type argument");
            }
            fun.type_params.clear();
        }
        // Bounds refer to paths and types in declaration-local tables.
        let parameters = |emit: &mut Emit<'_>| {
            let (params, wheres) = emit.type_params(decl, &f.generics, &f.bounds, None, true)?;
            if !wheres.is_empty() {
                return unsupported(decl, "a code helper with a where clause");
            }
            Ok(params)
        };
        let slot = self.runs.len();
        self.runs.push(run);
        let emitter = || Emit::new(resolved, sigs, body, &f.generics, f.file);
        if let Some(&at) = scope.repetition.get()
            && self.statements.is_empty()
        {
            for (name, arity) in [(EMPTY, 0), (APPEND, 2)] {
                let mut op = emitter();
                let node = op.node(at);
                let ty = op.handle(node)?;
                let args = (0..arity).map(|_| op.arg(node, ty)).collect();
                self.runs
                    .push(op.synthetic(name.into(), at, vec![], args, ty, None));
                self.statements.push((name.into(), arity));
            }
        }
        if let Some(&at) = scope.declarations.get() {
            let common = [
                DeclarationOp::Project,
                DeclarationOp::Initialize,
                DeclarationOp::Receiver,
                DeclarationOp::FragmentReceiver,
                DeclarationOp::WithParameters,
            ];
            let primitives = self
                .declarations
                .is_empty()
                .then_some(common)
                .into_iter()
                .flatten();
            let quotes = source.templates.iter().filter_map(|q| {
                let site = sigs.impl_quote(f.file, q.node)?;
                if matches!(
                    site.body,
                    crate::items::generated::MethodBody::Members
                        | crate::items::generated::MethodBody::Methods(_)
                ) {
                    return Some(DeclarationOp::Members(site.constructor.clone()));
                }
                site.body
                    .expression()
                    .is_none()
                    .then(|| DeclarationOp::Implementation(site.constructor.clone()))
            });
            // A Struct<S> view is an opaque range, whereas a generated
            // Struct and a Field are single handles. Preserve the checked
            // operand representation in each synthetic constructor.
            let mut views = FastMap::default();
            let types = emitter();
            let members = source
                .templates
                .iter()
                .filter_map(|q| sigs.member_quote(f.file, q.node))
                .flatten()
                .flat_map(crate::items::members::Member::sites)
                .filter(|m| !matches!(m.declaration, crate::items::members::Declaration::Splice(_)))
                .map(|m| {
                    for (i,at) in m.fields.iter().enumerate() {
                        if let Some(&ty) = body.exprs.get(at)
                            && matches!(types.view.kind(ty),Kind::Adt(id,_) if resolved.world.is_lang(id,"macros.struct")) {
                            let pos = usize::from(m.spelling.is_none()) + m.choice_operands().len() + i;
                            views.entry(m.constructor.clone()).or_insert_with(Vec::new).push(pos);
                        }
                    }
                    DeclarationOp::member(resolved,m)
                }).collect::<Vec<_>>();
            for primitive in primitives
                .chain(quotes)
                .chain(members)
                .chain(scope.parameters.take())
                .chain(
                    scope
                        .requirements
                        .take()
                        .into_iter()
                        .map(|(op, slot, node)| {
                            if let Some(slot) = slot {
                                self.subjects.required.push((id, slot, node));
                            }
                            op
                        }),
                )
            {
                let (name, arity) = primitive.signature();
                let mut op = emitter();
                let node = op.node(at);
                let ty = op.handle(node)?;
                let mut args = Vec::with_capacity(arity);
                for i in 0..arity {
                    let arg = match (&primitive, i) {
                        (
                            DeclarationOp::Member { name: None, .. }
                            | DeclarationOp::Parameter { .. },
                            0,
                        )
                        | (DeclarationOp::Require(_), 1) => op.name_type(node)?,
                        (
                            DeclarationOp::Member {
                                site,
                                choices,
                                name,
                                ..
                            },
                            pos,
                        ) if pos < *choices + usize::from(name.is_none())
                            || views.get(site).is_some_and(|slots| slots.contains(&pos)) =>
                        {
                            let array = op.struct_view_type(node)?;
                            op.intern(array)
                        }
                        (DeclarationOp::Member { constant: true, .. }, _) => {
                            op.intern(t::Ty::Int(t::IntTy::Usize))
                        }
                        _ => ty,
                    };
                    args.push(op.arg(node, arg));
                }
                self.runs
                    .push(op.synthetic(name.into(), at, vec![], args, ty, None));
                self.declarations.push(primitive);
            }
        }
        let captures = scope.inputs.get().map_or(0, Vec::len);
        let capture_params = |emit: &mut Emit<'_>, at: Node<'_>| -> R<Vec<t::Param>> {
            let mut params = Vec::with_capacity(captures);
            if captures != 0 {
                let ty = emit.handle(at)?;
                for g in &f.generics {
                    params.push(emit.arg(emit.node(g.decl), ty));
                }
            }
            Ok(params)
        };
        if let Some(id) = resolved.world.lang_item("macros.name")
            && !self.records.contains(&id)
            && (!scope.names.borrow().is_empty() || sigs.mentions_code_type(&own, id))
        {
            self.runs.push(emit_adt(resolved, sigs, None, id)?);
            self.register_record(sigs, id);
        }
        for (name, op, at) in scope.names.take() {
            if matches!(
                op,
                NameOp::AsStruct | NameOp::AsEnum | NameOp::GetAttribute(_)
            ) {
                let option = resolved.world.lang_item("option").ok_or_else(missing)?;
                self.literal_record(resolved, sigs, option)?;
            }
            if let NameOp::GetAttribute(record) = op {
                self.literal_record(resolved, sigs, record)?;
            }
            if !matches!(op, NameOp::Literal(_))
                && self.names.iter().any(|(known, _)| known == &name)
            {
                continue;
            }
            let mut request = emitter();
            let call = request.node(at);
            let ty = request.name_type(call)?;
            let params = match op {
                NameOp::Literal(_) => vec![],
                NameOp::Variable | NameOp::ByteLen => vec![request.arg(call, ty)],
                NameOp::Parameters | NameOp::Subject | NameOp::AsStruct | NameOp::AsEnum => {
                    let shape = request.struct_view_type(call)?;
                    let view = request.intern(shape);
                    vec![request.arg(call, view)]
                }
                NameOp::Source
                | NameOp::RecordFields(_)
                | NameOp::ParameterMode
                | NameOp::FunctionParameters
                | NameOp::FunctionName
                | NameOp::RecordName
                | NameOp::ParameterName
                | NameOp::Field
                | NameOp::BindVariant
                | NameOp::Payloads
                | NameOp::HasAttribute(_)
                | NameOp::GetAttribute(_) => {
                    let handle = request.handle(call)?;
                    vec![request.arg(call, handle)]
                }
                NameOp::ModeEqual(_) => {
                    let operand = call
                        .children()
                        .find(|n| !n.is_token())
                        .ok_or_else(missing)?;
                    let mode = request.expr_ty(operand)?;
                    vec![request.arg(call, mode), request.arg(call, mode)]
                }
                NameOp::ErrorAtSubject => {
                    let shape = request.struct_view_type(call)?;
                    let view = request.intern(shape);
                    vec![request.arg(call, view), request.arg(call, ty)]
                }
                NameOp::ErrorAt => {
                    let handle = request.handle(call)?;
                    vec![request.arg(call, handle), request.arg(call, ty)]
                }
                _ => vec![request.arg(call, ty), request.arg(call, ty)],
            };
            let result = match op {
                NameOp::ModeEqual(_)
                | NameOp::Equal
                | NameOp::NotEqual
                | NameOp::HasAttribute(_) => request.bool(),
                NameOp::ByteLen
                | NameOp::ErrorAt
                | NameOp::ErrorAtSubject
                | NameOp::GetAttribute(_) => request.expr_ty(call)?,
                NameOp::Variable | NameOp::BindVariant => request.handle(call)?,
                NameOp::RecordFields(_) => {
                    let shape = request.struct_view_type(call)?;
                    request.intern(shape)
                }
                NameOp::FunctionParameters
                | NameOp::ParameterMode
                | NameOp::Parameters
                | NameOp::Payloads
                | NameOp::AsStruct
                | NameOp::AsEnum => {
                    request.form = Some(Form::Run(&scope));
                    request.expr_ty(call)?
                }
                _ => ty,
            };
            self.runs
                .push(request.synthetic(name.clone(), at, vec![], params, result, None));
            self.names.push((name, op));
        }
        for &ArrayCall {
            ref name,
            method: op,
            at,
            receiver,
        } in scope.arrays.borrow().iter()
        {
            if self.arrays.iter().any(|(known, _)| known == name) {
                continue;
            }
            let mut request = emitter();
            request.form = Some(Form::Run(&scope));
            let call = request.node(at);
            let recv = request.node(receiver);
            let array = request.expr_ty(recv)?;
            let mut params = vec![request.arg(recv, array)];
            if matches!(op, ArrayMethod::Get { .. }) {
                let option = resolved.world.lang_item("option").ok_or_else(missing)?;
                if !self.records.contains(&option) {
                    self.runs.push(emit_adt(resolved, sigs, None, option)?);
                    self.register_record(sigs, option);
                }
            }
            if matches!(op, ArrayMethod::Get { .. } | ArrayMethod::Index) {
                let index = request.intern(t::Ty::Int(t::IntTy::Usize));
                params.push(request.arg(call, index));
            }
            let result = request.expr_ty(call)?;
            self.runs
                .push(request.synthetic(name.clone(), at, vec![], params, result, None));
            self.arrays.push((name.clone(), op));
        }
        for &(at, arg, ty) in scope.shapes.borrow().iter() {
            let mut descriptor = emitter();
            let mut constructor = emitter();
            let node = descriptor.node(at);
            let name = scope.shape(at, arg);
            let type_params = parameters(&mut descriptor)?;
            let shape = descriptor.ty(node, ty)?;
            let evidence = if node.kind() == K::TemplateExpr {
                Vec::new()
            } else {
                let call = body.calls.get(&at).ok_or_else(missing)?;
                self.subjects
                    .callers
                    .entry((call.function, arg))
                    .or_default()
                    .push(SubjectArgument {
                        caller: id,
                        node: at,
                        parameter: match descriptor.view.kind(ty) {
                            Kind::Param(i) => Some(i),
                            _ => None,
                        },
                    });
                let helper = &sigs.fns[call.function.0 as usize];
                let found = call.impls.as_deref().ok_or_else(missing)?;
                // As in impl_refs, stable within each parameter, even when
                // inherited slots follow all the written bounds.
                helper.bounds.iter().zip(found)
                .filter(|(b, _)| matches!(sigs.interner.global_kind(b.receiver), Kind::Param(k) if k as usize == arg))
                .map(|(_, met)| descriptor.impl_ref(node, met))
                .collect::<R<Vec<_>>>()?
            };
            let params = capture_params(&mut constructor, node)?;
            let code = constructor.handle(node)?;
            self.runs
                .push(constructor.synthetic(name.clone(), at, vec![], params, code, None));
            self.templates.push(Constructor {
                name: name.clone(),
                method: None,
                result_count: None,
                captures,
                index: true,
                arms: vec![],
                patterns: vec![],
                arm_holes: vec![],
                evidence,
                fragment: false,
                branch: None,
                template: descriptor.synthetic(name, at, type_params, vec![], shape, None),
            });
        }
        // Keep the local numbers only of quotes referenced by a
        // nested fill. No runtime value crosses into the evaluator.
        let mut frames = FastMap::<u32, FastMap<u32, t::LocalId>>::default();
        for q in &source.templates {
            if let Some(parent) = q.outer.filter(|_| !q.bindings.is_empty()) {
                frames.entry(parent).or_default();
            }
        }
        // Body parameter numbers include openings from earlier quotes.
        // Keep those numbers for lookup but export only this quote's captures.
        let mut generics = std::borrow::Cow::Borrowed(f.generics.as_slice());
        if !body.opened.is_empty() {
            for opened in &body.opened {
                if opened.index as usize != generics.len() {
                    return unsupported(decl, "missing opened type parameter");
                }
                generics.to_mut().push(crate::items::Generic {
                    name: opened.name.clone(),

                    ..crate::items::self_generic(true)
                });
            }
            for field in scope.fields.values().flatten() {
                let Some(param) = generics.to_mut().get_mut(field.parameter) else {
                    return unsupported(decl, "missing opened field type");
                };
                param.copy = field.bounds.copy;
                param.maybe_linear = !field.bounds.discard;
            }
        }
        for q in &source.templates {
            // Emit exactly the constructors requested while lowering the guest.
            // A quote may have both a member inventory and a staged body.
            if !scope.staged_quotes.borrow().contains(&q.node) {
                continue;
            }
            let mut constructor = emitter();
            constructor.form = Some(Form::Run(&scope));
            let fields = scope.fields.get(&q.node).map_or(&[][..], Vec::as_slice);
            let generics = generics.as_ref();
            let mut quote = Emit::new(resolved, sigs, body, generics, f.file);
            quote.form = Some(Form::Quote(q));
            let template = quote.node(q.node);
            let site = sigs.impl_quote(f.file, q.node);
            let method = site.and_then(|s| s.body.expression());
            let result_count = if let Some(at) = site.and_then(|s| s.result_count) {
                let slot = q
                    .splices
                    .iter()
                    .position(|&i| i == at)
                    .ok_or_else(|| Unsupported::new(at, "missing method result count"))?;
                Some(captures + fields.len() + slot)
            } else {
                None
            };
            let mut code = capture_params(&mut constructor, template)?;
            for field in fields {
                let operand = constructor.node(field.operand);
                let ty = constructor.expr_ty(operand)?;
                code.push(constructor.arg(operand, ty));
            }
            let mut holes = vec![];
            let mut arm_holes = vec![];
            let mut patterns = vec![];
            for &s in &q.splices {
                let n = quote.node(s);
                let (boxed, ty) = if matches!(n.kind(), K::SelfLower | K::Ident) {
                    let local = body.locals.get(&s).ok_or_else(missing)?;
                    let ty = match n.parent().and_then(|p| p.proof_annotation()) {
                        // This handle denotes the actual method parameter.
                        // Its proposition belongs to the checked signature,
                        // in the method's term table. At placement, read
                        // that binding's proof type and check every use.
                        Some(pt) => quote.proof_from_callee(pt),
                        None => quote.ty(n, local.ty)?,
                    };
                    (constructor.handle(n)?, ty)
                } else {
                    (constructor.expr_ty(inner(n)?)?, quote.expr_ty(n)?)
                };
                code.push(constructor.arg(n, boxed));
                let parameter = quote.arg(n, ty);
                if let Some(parent) = n.parent().filter(|p| p.kind() == K::MatchExpr)
                    && parent
                        .child(K::LBrace)
                        .is_some_and(|b| n.index() > b.index())
                {
                    let before = parent
                        .children()
                        .take_while(|e| e.index() < n.index())
                        .filter(|e| e.kind() == K::MatchArm)
                        .count();
                    arm_holes.push(t::place::ArmHole {
                        owner: t::NodeId(parent.index()),
                        before,
                        parameter: parameter.local,
                    });
                }
                if let Some(pattern) = n.parent().filter(|p| p.kind() == K::MacroPat)
                    && !pattern
                        .parent()
                        .is_some_and(|p| p.kind() == K::ClosureParam)
                {
                    patterns.push((t::NodeId(pattern.index()), parameter.local));
                }
                holes.push(parameter);
            }
            let name = name(&path, q);
            let ret = if template.kind() == K::FieldInit {
                constructor.handle(template)?
            } else {
                constructor.expr_ty(template)?
            };
            self.runs
                .push(constructor.synthetic(name.clone(), q.node, vec![], code, ret, None));
            let branch = if let Some(outer) = q.outer.filter(|_| !q.bindings.is_empty()) {
                let mut bindings = Vec::with_capacity(q.bindings.len());
                let frame = frames.get(&outer).ok_or_else(missing)?;
                for decl in &q.bindings {
                    let Some(&from) = frame.get(decl) else {
                        return unsupported(template, "missing enclosing template binding");
                    };
                    let token = quote.node(*decl);
                    let local = body.locals.get(decl).ok_or_else(missing)?;
                    let ty = quote.ty(token, local.ty)?;
                    let here = quote.declare(token, token.text(quote.text), ty, local.mutable);
                    bindings.push((here, from));
                }
                Some(Branch {
                    outer: t::NodeId(outer),
                    bindings,
                })
            } else {
                None
            };
            let elements = template
                .parent()
                .filter(|p| crate::templates::array_fill(*p))
                .and_then(|p| p.parent());
            let stored = quote.fragment_list(template, "macros.elem");
            let arm_list = quote.fragment_list(template, "macros.arm");
            let quoted = match method {
                Some(at) => {
                    let block = quote.node(at);
                    if block.parent().is_some_and(|m| m.child(K::Logic).is_some()) {
                        quote.logic = true;
                    } else {
                        quote.returning = block.parent();
                        quote.note_returns(block);
                    }
                    block
                }
                None if elements.is_some() || stored || arm_list => template,
                None if template.kind() == K::FieldInit => template
                    .children()
                    .filter(|n| !n.is_token())
                    .nth(1)
                    .ok_or_else(missing)?,
                None => inner(template)?,
            };
            let fragment = stored
                || q.outer.is_none()
                    && quoted.kind() == K::Block
                    && quoted.child(K::LBrace).is_none();
            if let Some(crate::items::generated::MethodBody::Expression { mode, places, .. }) =
                site.map(|s| &s.body)
                && *mode != Mode::Val
            {
                // Reuse the checked signature for single and tuple accessors.
                let places = !places.is_empty();
                yielded(quoted, places, &mut quote.yields);
                returned(quoted, places, &mut quote.yields);
            }
            let mut arms = vec![];
            let (ret, tail) = if arm_list {
                if template
                    .children()
                    .any(|a| a.kind() == K::MatchArm && a.child(K::Ident).is_some())
                {
                    return unsupported(template, "a named arm requires an enclosing scrutinee");
                }
                arms = quote.typed_arms(template, None)?;
                if quote.moves {
                    return unsupported(
                        template,
                        "a stored arm cannot move a non-Copy binding yet",
                    );
                }
                let first = arms
                    .first()
                    .ok_or_else(|| Unsupported::new(q.node, "expected a typed arm"))?;
                (first.body.ty, None)
            } else {
                let tail = if stored || elements.is_some() {
                    let entries = crate::check::exprs(template)
                        .into_iter()
                        .map(|e| quote.value(e))
                        .collect::<R<Vec<_>>>()?;
                    // A contextual loop already has an element type. A stored
                    // list keeps the type of every entry until its use.
                    let (ty, kind) = if let Some(hole) = elements {
                        let elem = quote.expr_ty(hole)?;
                        let ty = quote.intern(t::Ty::Array {
                            elem,
                            len: t::LenKey::Lit(entries.len() as u64),
                        });
                        (ty, t::ExprKind::Array(entries))
                    } else {
                        let ty = quote
                            .intern(t::Ty::Tuple(entries.iter().map(|value| value.ty).collect()));
                        (ty, t::ExprKind::Tuple(entries))
                    };
                    quote.node_expr(template, ty, kind)
                } else {
                    quote.value(quoted)?
                };
                (tail.ty, Some(tail))
            };
            if !arm_holes.is_empty() && (branch.is_some() || fragment) {
                return unsupported(
                    template,
                    "a nested sequence needs an expression or arm quotation",
                );
            }
            if let Some(frame) = frames.get_mut(&q.node) {
                *frame = std::mem::take(&mut quote.local_index);
            }
            let mut type_params = parameters(&mut quote)?;
            for field in fields {
                let mut bounds = Vec::new();
                for &interface in &field.bounds.traits {
                    bounds.push(quote.trait_ref(
                        template,
                        &crate::items::TraitApplication {
                            interface,
                            receiver: field.receiver,
                            arguments: vec![],
                        },
                    )?);
                }
                type_params.push(t::TyParam {
                    name: param_name(generics, field.parameter),
                    bounds,
                    default: None,
                    maybe_linear: !field.bounds.discard,
                    maybe_local: true,
                    maybe_foreign: false,
                    closed: false,
                    copy: field.bounds.copy,
                    logical: false,
                    r#const: false,
                });
            }
            let body = quote.synthetic(name.clone(), q.node, type_params, holes, ret, tail);
            self.templates.push(Constructor {
                branch,
                fragment,
                arms,
                arm_holes,
                patterns,
                name,
                method: site.map(|s| s.constructor.clone()),
                result_count,
                captures: captures + fields.len(),
                index: false,
                evidence: vec![],
                template: body,
            });
        }
        if source.entry {
            let mut entry = emitter();
            let type_params = parameters(&mut entry)?;
            let mut params = vec![];
            for p in &f.params {
                let n = entry.node(p.decl);
                let ty = entry.ty(n, p.ty)?;
                params.push(entry.arg(n, ty));
            }
            let ret = entry.ty(decl, f.ret)?;
            self.entries.push((
                id,
                entry.synthetic(path, f.node, type_params, params, ret, None),
            ));
        }
        Ok((!source.entry).then_some(slot))
    }
}

impl<'a> Emit<'a> {
    // A variable hole has a fresh synthetic local at every occurrence.
    // Resolve its source binding instead. The field's opened index is
    // shared within a quote, independently of the base variable.
    fn quote_base(&self, mut base: Node<'a>) -> Option<u32> {
        while base.kind() == K::ParenExpr {
            base = crate::check::first_expr(base)?;
        }
        if self.variable_splice(base) {
            base = crate::check::first_expr(base)?;
        }
        let Def::Local(binding) = self.def_of_path(base)? else {
            return None;
        };
        Some(binding.decl)
    }

    fn opaque_place(&self, at: Node<'a>) -> Option<(u32, u32)> {
        if at.kind() != K::FieldExpr
            || !at
                .children()
                .skip_while(|c| c.kind() != K::Dot)
                .any(|c| c.kind() == K::Splice)
        {
            return None;
        }
        let Kind::Param(slot) = self.view.kind(*self.body.exprs.get(&at.index())?) else {
            return None;
        };
        Some((self.quote_base(crate::check::first_expr(at)?)?, slot))
    }

    pub(super) fn restore_field(&mut self, at: Node<'a>) {
        if let Some((root, slot)) = self.opaque_place(at) {
            self.opaque_moves.remove(&(root, slot));
        } else if let Some(root) = self.quote_base(at) {
            self.opaque_moves.retain(|&(r, _)| r != root);
        }
    }

    // Called only for a typed by-value read. Borrows, copies and place
    // projections never enter this path. Concrete aliasing through
    // different handles remains a check on the assembled method.
    pub(super) fn note_field_move(&mut self, at: Node<'a>) -> R<()> {
        let Some((root, slot)) = self.opaque_place(at) else {
            return Ok(());
        };
        if !self.opaque_moves.insert((root, slot)) {
            return Err(Unsupported {
                node: at.index(),
                what: format!("field `{}` is moved twice", at.text(self.text)),
                problem: Some(SourceProblem::MacroMove),
            });
        }
        Ok(())
    }
}
