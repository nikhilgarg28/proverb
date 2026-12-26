//! Erasure of chapter 13 Core to the runtime IR (`core.dyn.erasure`).
//!
//! What runs is the program with its logic taken out: logical terms and
//! types, `let`, `take`, `put`, `unpack`, `destruct`, `pack`, `select` and
//! `release`, the proofs in places, the logical parameters and arguments of
//! calls, joins and loops, and every call of an erased function (RFC 0023)
//! have no run-time effect. The rest maps to the IR form by form:
//!
//! | Core | IR |
//! |---|---|
//! | `var x: T` | a local of `T`'s runtime type |
//! | `p := r` | `Assign`; a call of an erased function gives its result type's one value |
//! | `case o of` on `bool` / an enum | `If` / `Case` binding the runtime payload |
//! | `case M p of` | `If` on the place / `CasePlace`; arms read `p@V` |
//! | `join J = s1 in s2` | `Block[Loop(J, s2), s1]`; `jump J` is `Break(J)` |
//! | `loop L { s1 }; s2` | `Block[Loop(L, s1), s2]` |
//! | `hold x = M p` | `x` names the place `p`, its indices evaluated at the hold |
//! | `hold x = f(..)` | a call returning one pointer per yielded place |
//! | `return places (p..)` | return their addresses |
//! | `enter v := f(&x)` | a call |
//! | `end x` | `End` |
//!
//! A parameter or hold of tuple type taken by `&` or `&mut` is one pointer
//! per runtime component (`core.place-tuple.runtime`, RFC 0024).
//!
//! Generic functions are specialized: every function with no type
//! parameters is a root, and each call, function address or trait member
//! call at closed type arguments asks for an instance. Instances are
//! lowered concurrently as discovered and linked in the order they were
//! first asked for, so the output does not depend on the thread count.

mod body;
mod data;
mod functions;
mod limits;
mod link;
mod live;
pub use live::{LibraryInstances, LinkedPatch, LiveSession, PendingRevision, Revision};
mod request;
pub use request::{DataKey, DataRef, DataRequest, Erasure, LocalBody, LocalData, Request};
pub use ty::RTy as RuntimeType;
mod ty;

use proverb_core::chapter13 as c;
use proverb_core::intern::FxMap;

use crate::{Error, ErrorKind, Program, Result};

pub(crate) fn unsupported(what: &str) -> Error {
    Error {
        kind: ErrorKind::Unsupported,
        function: None,
        message: format!("the compiler does not support {what} yet"),
        path: vec![],
    }
}

/// The error of a program with a run-time type `t`, declared aligned to a
/// number `n` that is no alignment (`layout.repr.align`).
fn misaligned(t: &ty::RTy, n: u64) -> Error {
    Error {
        kind: ErrorKind::Refused,
        function: None,
        message: format!(
            "`{t}` cannot be built: its alignment {n} is not a power of two of at most 2^28"
        ),
        path: vec![],
    }
}

fn rejected(e: c::error::CoreError) -> Error {
    Error {
        kind: ErrorKind::Rejected,
        function: (!e.decl.is_empty()).then(|| e.decl.clone()),
        message: e.to_string(),
        path: e.path.clone(),
    }
}

/// A chapter 13 program the chapter 13 checker accepted. The constructor is
/// the checking boundary: erasure reads only checked programs.
pub struct Checked13<'p> {
    st: &'p proverb_store::terms::Store,
    program: &'p c::Program,
}

impl<'p> Checked13<'p> {
    /// Recheck a fully filled revision in a live session. Return the
    /// number of local judgments retained from its last successful check.
    pub fn in_session(
        st: &'p mut proverb_store::terms::Store,
        program: &'p c::Program,
        session: &mut c::check::Session,
        threads: usize,
    ) -> std::result::Result<(Self, usize), c::error::CoreError> {
        let reused = session.check(st, program, threads)?;
        Ok((Self { st, program }, reused))
    }

    pub fn new(st: &'p mut proverb_store::terms::Store, program: &'p c::Program) -> Result<Self> {
        c::check::check_program(st, program).map_err(rejected)?;
        Ok(Checked13 { st, program })
    }

    /// Recheck a serialized program. Supplied proofs must stand on
    /// their own, without elaboration or a search for missing terms.
    pub fn verifying_parallel(
        st: &'p mut proverb_store::terms::Store,
        program: &'p c::Program,
        library: Option<&c::kernel::LibraryKernel>,
        threads: usize,
    ) -> std::result::Result<Self, c::error::CoreError> {
        c::check::check_parallel(st, program, None, library, threads)?;
        Ok(Self { st, program })
    }

    /// Check a program whose holes elaboration's `search` fills, in one
    /// pass, and write what each resolved to in (`elab.hole`): the program
    /// left is the one that pass checked.
    pub fn filling(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
    ) -> std::result::Result<Self, c::error::CoreError> {
        Self::filling_parallel(st, program, search, None, 1)
    }

    /// [`Checked13::filling`] on a program after a library checked
    /// already: the bodies in the validated library prefix are not
    /// checked again (`core.syntax.decls`), and the library's logical
    /// declarations come from its admitted environment when given.
    pub fn filling_after(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
        library: Option<&c::kernel::LibraryKernel>,
    ) -> std::result::Result<Self, c::error::CoreError> {
        Self::filling_parallel(st, program, search, library, 1)
    }

    /// As filling_after, with a bounded worker count for body checks.
    pub fn filling_parallel(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
        library: Option<&c::kernel::LibraryKernel>,
        threads: usize,
    ) -> std::result::Result<Self, c::error::CoreError> {
        c::check::check_and_fill(st, program, search, library, threads)?;
        Ok(Checked13 { st, program })
    }

    pub fn program(&self) -> &'p c::Program {
        self.program
    }

    /// The target the program was checked for, little-endian and with the
    /// pointer-sized C model, which Core does not state.
    pub fn target(&self) -> proverb_target::Target {
        use proverb_target::{Endian, PointerWidth, Target};
        let width = match self.program.pointer_width {
            Some(32) => PointerWidth::W32,
            _ => PointerWidth::W64,
        };
        Target {
            scalar_align: self.program.scalar_align,
            ..Target::new(width, Endian::Little)
        }
    }

    /// The store the program's terms are in.
    pub fn store(&self) -> &'p proverb_store::terms::Store {
        self.st
    }
}

/// The declarations of a program, by name: the frozen input every work item
/// reads.
pub(crate) struct Cx<'p> {
    pub(crate) p: &'p c::Program,
    /// The store of the program's terms, read only: erasure makes no term
    /// (indices are erased), and only prints types that mention one.
    pub(crate) st: &'p proverb_store::terms::Store,
    pub(crate) structs: FxMap<&'p str, &'p c::StructDecl>,
    pub(crate) enums: FxMap<&'p str, &'p c::EnumDecl>,
    // Positions are meaningful only within a Core-validated ordered namespace.
    functions: functions::Functions,
    track_reads: bool,
    /// The runtime statics, in declaration order: an IR static's index is
    /// its position here.
    pub(crate) statics: Vec<RuntimeStatic<'p>>,
    pub(crate) static_ids: FxMap<&'p str, usize>,
    /// Concrete ABI requirements and their dynamic callers.
    constraints: Sharing,
    /// [`Cx::may_misalign`], once it is asked for.
    may_misalign: std::sync::OnceLock<std::collections::HashSet<&'p str>>,
    /// The target the program is erased for: its pointer width sizes
    /// pointers, `usize` and every size and offset.
    pub(crate) target: proverb_target::Target,
}

/// A static that has a runtime value, and the type of its storage.
pub(crate) struct RuntimeStatic<'p> {
    pub(crate) decl: &'p c::StaticDecl,
    /// For a `str`, the bytes of its text: `[u8; n]`.
    pub(crate) storage: ty::RTy,
}

// Retained revisions need reverse edges for future invalidation. A
// projection is immutable and can discover the same fixed point one
// reachable component at a time. Its graph is never used for replay.
enum Sharing {
    Complete(body::Constraints),
    Projected(std::sync::Mutex<body::Constraints>),
}
impl Sharing {
    fn into_complete(self) -> body::Constraints {
        match self {
            Self::Complete(graph) => graph,
            Self::Projected(_) => unreachable!("a projected graph cannot be published"),
        }
    }
}

impl<'p> Cx<'p> {
    fn forced(&self, name: &str) -> bool {
        match &self.constraints {
            Sharing::Complete(graph) => graph.contains(name),
            Sharing::Projected(graph) => graph
                .lock()
                .expect("sharing constraints")
                .demand(self, name),
        }
    }

    /// A function's signature: declared, or the built-in tuple scope's
    /// (`Kernel.Program.sigOf`).
    pub(crate) fn signature(&self, name: &str) -> Option<std::borrow::Cow<'p, c::FnSig>> {
        match self.fn_id(name) {
            Some(i) => self.runtime_signature(i).map(std::borrow::Cow::Borrowed),
            None => self
                .tuple_scope_fn(name)
                .map(|(s, _)| std::borrow::Cow::Owned(s)),
        }
    }

    /// The implementation evidence names: declared, or the built-in one for
    /// tuples of scopes (`Kernel.Program.implNamed`).
    pub(crate) fn impl_named(&self, name: &str) -> Option<std::borrow::Cow<'p, c::Impl>> {
        use std::borrow::Cow;
        match self.p.impls.iter().find(|i| i.name == name) {
            Some(i) => Some(Cow::Borrowed(i)),
            None => c::kernel::tuple_scope_impl(self.p, name, None).map(Cow::Owned),
        }
    }

    pub(crate) fn runtime_signature(&self, i: usize) -> Option<&'p c::FnSig> {
        let sig = &self.p.fns[i].1;
        (!sig.erased).then_some(sig)
    }

    /// A function's body: declared, or the built-in tuple scope's
    /// (`Kernel.Program.bodyOf`).
    pub(crate) fn body(&self, name: &str) -> Option<std::borrow::Cow<'p, c::Stmt>> {
        match self.fn_id(name) {
            Some(_) => self.declared_body(name).map(std::borrow::Cow::Borrowed),
            None => self
                .tuple_scope_fn(name)
                .map(|(_, b)| std::borrow::Cow::Owned(b)),
        }
    }

    /// `usize` of the target: the type of sizes, offsets and indexes.
    pub(crate) fn usize_rty(&self) -> ty::RTy {
        ty::RTy::Size {
            bits: self.target.pointer_width.bits(),
            signed: false,
        }
    }

    /// The `usize` constant `n` (a `u32` one on a 32-bit target, as every
    /// `u32` constant is).
    pub(crate) fn usize_const(&self, n: u64) -> crate::Operand {
        match self.target.pointer_width.bits() {
            32 => crate::Operand::U32(u32::try_from(n).expect("a size within the target's usize")),
            bits => crate::Operand::Integer {
                bits,
                signed: false,
                value: crate::IntegerValue::Unsigned(u128::from(n)),
            },
        }
    }

    /// The number that a struct type is declared aligned to
    /// (`Kernel.Program.alignNumber`).
    fn align_number(&self, t: &c::Ty) -> Option<u64> {
        let c::Ty::Named { name, args, .. } = t else {
            return None;
        };
        let d = self.structs.get(name.as_str())?;
        d.align.as_ref()?;
        d.align_number(&ty::bind(&d.type_params, args).ok()?)
    }

    /// The alignment in bytes that a struct type is declared with
    /// (`layout.repr.align`, `Kernel.Program.declaredAlign`).
    pub(crate) fn declared_align(&self, t: &c::Ty) -> Option<u64> {
        self.align_number(t).and_then(proverb_target::alignment)
    }

    fn new(
        st: &'p proverb_store::terms::Store,
        p: &'p c::Program,
        target: proverb_target::Target,
        prior: Option<functions::Rows>,
    ) -> Result<Cx<'p>> {
        let mut cx = Cx {
            p,
            st,
            target,
            structs: p.structs.iter().map(|d| (d.name.as_str(), d)).collect(),
            enums: p.enums.iter().map(|d| (d.name.as_str(), d)).collect(),
            track_reads: false,
            functions: functions::Functions::new(p, prior),
            statics: vec![],
            static_ids: FxMap::default(),
            constraints: Sharing::Complete(Default::default()),
            may_misalign: Default::default(),
        };
        for decl in &p.statics {
            let storage = match decl.init.text() {
                Some(value) => ty::RTy::Array(
                    Box::new(ty::RTy::Int {
                        bits: 8,
                        signed: false,
                    }),
                    value.len() as u64,
                ),
                None => cx.rty(&decl.ty)?,
            };
            if storage.is_runtime() {
                cx.static_ids.insert(decl.name.as_str(), cx.statics.len());
                cx.statics.push(RuntimeStatic { decl, storage });
            }
        }
        Ok(cx)
    }
}

impl Cx<'_> {
    /// The function [`c::kernel::tuple_scope_name`] names, generic over the
    /// component types, each bounded by `Scope`: its signature is the
    /// trait's member at the tuple, and its body calls the member of each
    /// component on its component place, `enter` in order and `exit` in
    /// reverse (`core.check.enter.tuple`, `Kernel.Program.tupleScopeFn`).
    /// The checker checks the tuple's `enter` and `exit` where they are
    /// called, so only erasure reads it, which ignores every index: the
    /// components' types are written without theirs.
    pub(crate) fn tuple_scope_fn(&self, g: &str) -> Option<(c::FnSig, c::Stmt)> {
        use c::{Arg, Callee, Operand, Place, RVal, Stmt, Target, Ty};
        let (of, m) = g.rsplit_once('.')?;
        let i = c::kernel::tuple_scope_impl(self.p, of, None)?;
        c::kernel::lookup(&i.members, m)?;
        let t = self.p.traits.iter().find(|t| t.name == i.r#trait)?;
        let msig = c::kernel::lookup(&t.members, m)?;
        let parts: Vec<Ty> = i
            .type_params
            .iter()
            .map(|q| Ty::Param {
                name: q.name.clone(),
            })
            .collect();
        // each component meets the trait by its parameter's one bound
        let met = |u: &Ty| c::Ev::Bound {
            recv: u.clone(),
            k: 0,
            via: vec![],
        };
        let me = c::Ev::Impl {
            name: i.name.clone(),
            types: parts.clone(),
            indices: vec![],
            reqs: parts.iter().map(met).collect(),
        };
        let mut sig = body::close_sig_ev_over(
            self,
            msig,
            &c::kernel::lead_at(t, vec![]),
            &vec![("Self".to_string(), i.ty.clone())],
            &vec![("Self".to_string(), vec![me])],
            &i.type_params,
        );
        sig.type_params = i.type_params.clone();
        let n = parts.len();
        // a component's associated type, its index erased
        let of = |name: &str, j: usize| Ty::Assoc {
            r#trait: i.r#trait.clone(),
            name: name.to_string(),
            args: vec![parts[j].clone()],
            indices: vec![],
            evidence: c::Evidence(vec![met(&parts[j])]),
        };
        let this = sig.params.first()?.0.clone();
        let loc = |x: &str| Place::Loc { x: x.to_string() };
        let field = |p: Place, f: &str| Place::Field {
            p: Box::new(p),
            f: f.to_string(),
        };
        // `x: ty := r; rest`
        let bind = |x: &str, ty: Ty, r: RVal, rest: Stmt| Stmt::Var {
            x: x.to_string(),
            ty,
            rest: Box::new(Stmt::Assign {
                p: loc(x),
                r,
                rest: Box::new(rest),
            }),
        };
        let tuple_of = |parts: Vec<Place>| RVal::Tuple {
            elems: (parts.into_iter()).map(|p| Operand::Move { p }).collect(),
            ty: None,
            logical: vec![],
        };
        // the member of component `j`, on its place
        let call = |j: usize, held: Option<Place>| RVal::Call {
            f: Target {
                callee: Callee::Member {
                    r#trait: i.r#trait.clone(),
                    args: vec![parts[j].clone()],
                    m: m.to_string(),
                    indices: vec![],
                },
                types: vec![],
                indices: vec![],
                evidence: vec![met(&parts[j])],
            },
            args: std::iter::once(Arg::Shr {
                p: field(loc(&this), &j.to_string()),
            })
            .chain(held.map(|p| Arg::Val {
                o: Operand::Move { p },
            }))
            .collect(),
            largs: vec![],
            binds: vec![],
            apart: vec![],
        };
        let out = |j: usize| format!("part{j}");
        let body = if m == "enter" {
            // each component yields what is inside it and what is held; the
            // tuple yields the tuple of the first and that of the second
            let all = |name: &str| Ty::tuple((0..n).map(|j| of(name, j)).collect());
            let each = |f: &str| tuple_of((0..n).map(|j| field(loc(&out(j)), f)).collect());
            let r = Ty::tuple(vec![all("Inside"), all("Held")]);
            sig.ret = c::FnResult::Owned { ty: r.clone() };
            let done = Stmt::Ret {
                o: Operand::Move { p: loc("result") },
                gives: vec![],
            };
            let result = tuple_of(vec![loc("inside"), loc("held")]);
            let done = bind("result", r, result, done);
            let done = bind("held", all("Held"), each("1"), done);
            let done = bind("inside", all("Inside"), each("0"), done);
            (0..n).rev().fold(done, |rest, j| {
                let ty = Ty::tuple(vec![of("Inside", j), of("Held", j)]);
                bind(&out(j), ty, call(j, None), rest)
            })
        } else {
            // each component is passed its own part of what is held, the
            // last one first
            let [_, (held, _)] = sig.params.as_slice() else {
                return None;
            };
            let done = Stmt::Ret {
                o: Operand::Const { c: c::Const::Unit },
                gives: vec![],
            };
            (0..n).fold(done, |rest, j| {
                let held = field(loc(held), &j.to_string());
                bind(&out(j), Ty::tuple(vec![]), call(j, Some(held)), rest)
            })
        };
        Some((sig, body))
    }
}

/// A runtime function at closed type arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Instance {
    pub(crate) name: String,
    pub(crate) types: Vec<c::Ty>,
    pub(crate) key: InstanceKey,
    /// The evidence for each bound of its type parameters at `types`
    /// (`core.check.evidence`): by it a member call picks its function and
    /// a projection its type. Not part of the key: evidence is canonical.
    pub(crate) evidence: Vec<c::Ev>,
}

/// A runtime symbol, independent of display syntax, discovery order,
/// store IDs and the position of a method in its table. An adapter and
/// a specialized definition implement the same externally callable symbol.
/// Artifact validity also depends on policy, layout and the checked inputs.
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize)]
pub enum InstanceKey {
    Function {
        name: String,
        arguments: Vec<RuntimeType>,
    },
    Shared(String),
    /// A closed receiver and the exact type arguments used in dispatch.
    /// The bound's logical indices do not select a runtime implementation.
    Thunk {
        r#trait: String,
        member: String,
        receiver: Box<RuntimeType>,
        arguments: Vec<u8>,
    },
    Glue(RuntimeType),
    /// None is the common entry of records with no cleanup.
    RecordDrop(Option<RuntimeType>),
    /// A struct or enum and its const arguments.
    SharedNamedGlue(String, Vec<u64>),
    SharedTupleGlue(usize),
    /// What foreign code calls for an exported function whose result C sees
    /// as a struct (`foreign.result`).
    CResult {
        name: String,
        arguments: Vec<RuntimeType>,
    },
    /// The call through a pointer of this `extern fn` type.
    ForeignCall(RuntimeType),
}

impl InstanceKey {
    fn root(name: &str) -> Self {
        Self::Function {
            name: name.into(),
            arguments: vec![],
        }
    }
    /// Source bodies and their adapters follow declaration priorities.
    /// Synthetic jobs have no declaration and use their portable symbol.
    pub fn scheduling_key(&self, plan: c::check::BodySchedule<'_>) -> [u8; 32] {
        match self {
            Self::Function { name, .. } | Self::Shared(name) | Self::CResult { name, .. } => {
                plan.key(name)
            }
            _ => self.symbol(),
        }
    }

    /// The same identity before discovery, after linking and in packed IR.
    pub fn symbol(&self) -> [u8; 32] {
        if let Self::Function { name, arguments } = self
            && arguments.is_empty()
        {
            return crate::ir::source_symbol(name);
        }
        // A tagged tree of ordered fields, with neither arena indices nor
        // maps. Stream into the digest without allocating a second copy.
        let mut hash = blake3::Hasher::new_derive_key("proverb generated instance v1");
        serde_json::to_writer(&mut hash, self).expect("an instance key is a serializable tree");
        *hash.finalize().as_bytes()
    }

    fn displayed_arguments(&self) -> &[RuntimeType] {
        match self {
            Self::Function { arguments, .. } | Self::CResult { arguments, .. } => arguments,
            // Trait arguments already appear in the display label.
            Self::Thunk { receiver, .. } => std::slice::from_ref(receiver),
            Self::Glue(t) | Self::RecordDrop(Some(t)) | Self::ForeignCall(t) => {
                std::slice::from_ref(t)
            }
            _ => &[],
        }
    }
}

/// A static the lowered function refers to by the key the linker makes it
/// from: a trait's member table, or a type record, at a concrete type.
///
/// A member table is of a trait at its arguments (`Join<u32>` at `u32`): the
/// implementation its entries run is the one at the receiver and those
/// arguments (`core.check.trait`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Table {
    Members(c::Bound),
    Record,
}

/// What the name of the function that foreign code calls has behind the name
/// of the function that it calls ([`InstanceKey::CResult`]).
pub(crate) const C_RESULT: &str = "<result>";

/// The name of every call through a pointer to foreign code
/// ([`InstanceKey::ForeignCall`]).
pub(crate) const FOREIGN_CALL: &str = "$call";

/// The name of the drop entry of the records of types with no cleanup.
pub(crate) const RECORD_DROP_NONE: &str = "$drop.none";

/// The prefix of the name of a constructor's shared glue.
pub(crate) const SHARED_GLUE: &str = "$drop.shared";

/// The name of the drop entry of a concrete type's record.
pub(crate) const RECORD_DROP: &str = "$drop.record";

/// The name of every drop glue instance; `$` keeps it apart from source
/// names, and its type argument tells the instances apart.
pub(crate) const GLUE: &str = "$drop";

pub(crate) fn trait_decl<'p>(cx: &Cx<'p>, r#trait: &str) -> Result<&'p c::TraitDecl> {
    cx.p.traits
        .iter()
        .find(|d| d.name == r#trait)
        .ok_or_else(|| unsupported("a trait the program does not declare"))
}

/// The traits whose member tables a shared body takes for the type
/// parameter `p`: each bound and, transitively, its supertraits, first
/// occurrence first (`Kernel.Program.boundClosure`).
pub(crate) fn bound_tables(cx: &Cx<'_>, p: &c::TyParam) -> Vec<String> {
    bound_refs(cx, p).into_iter().map(|b| b.r#trait).collect()
}

/// The bounds whose member tables a shared body takes for the type
/// parameter `p`, as [`bound_tables`] lists them, each with its trait's
/// arguments over the declaration's type parameters. Multiple paths to the
/// same runtime application share one slot. Logical indices and associated
/// equalities constrain the implementation but do not select it.
pub(crate) fn bound_refs(cx: &Cx<'_>, p: &c::TyParam) -> Vec<c::Bound> {
    let impls = c::kernel::Impls {
        program: cx.p,
        scope: &[],
    };
    let me = c::Ty::Param {
        name: p.name.clone(),
    };
    let mut out: Vec<c::Bound> = vec![];
    for b in &p.bounds {
        for j in impls.closure_types(&me, b) {
            let j = own_bound(cx, &j, &[]);
            if !out
                .iter()
                .any(|o| o.r#trait == j.r#trait && o.args == j.args)
            {
                out.push(j);
            }
        }
    }
    out
}

/// The bound `b` with the type parameters `params` replaced as `s` says, by
/// the evidence `evs` for their bounds, in its arguments: each closed as a
/// value type is ([`Cx::close_ev`]), so an associated type among them is the
/// one that evidence gives, or that a bound of `scope` fixes.
pub(crate) fn bound_at(
    cx: &Cx<'_>,
    b: &c::Bound,
    params: &[c::TyParam],
    s: &ty::Subst,
    evs: &ty::EvSubst,
    scope: &[c::TyParam],
) -> c::Bound {
    let close = |t| cx.close_ev(t, s, evs, params, scope);
    c::Bound {
        r#trait: b.r#trait.clone(),
        args: b.args.iter().map(close).collect(),
        indices: b.indices.clone(),
        bindings: b
            .bindings
            .iter()
            .map(|(n, t)| (n.clone(), close(t)))
            .collect(),
    }
}

/// The bound `b` of a declaration, over that declaration's own parameters.
pub(crate) fn own_bound(cx: &Cx<'_>, b: &c::Bound, scope: &[c::TyParam]) -> c::Bound {
    bound_at(cx, b, &[], &vec![], &vec![], scope)
}

/// The runtime members of a trait, in declaration order: the first entries
/// of its member table. The words of a type record follow them for each
/// associated type.
pub(crate) fn runtime_members<'p>(
    cx: &Cx<'p>,
    r#trait: &str,
) -> Result<Vec<&'p (String, c::FnSig)>> {
    let decl = trait_decl(cx, r#trait)?;
    Ok(decl.members.iter().filter(|(_, s)| !s.erased).collect())
}

/// How one instance of a generic function is compiled
/// (issues/witness-table-dictionaries.md, plan step 9). Both give a function
/// of the instance's name and concrete signature, so callers, function
/// addresses and the backends never see which was chosen.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compile {
    /// The generic body with the type arguments substituted.
    Specialized,
    /// An adapter that passes witnesses to the one shared body.
    Shared,
}

/// Which instances of generic functions are specialized and which go
/// through their function's shared body (issues/witness-table-dictionaries.md,
/// P1). The choice is made from the program and the type arguments alone, so
/// it is the same on every thread and for every thread count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Specialization {
    /// Every instance is specialized.
    AlwaysSpecialize,
    /// Every instance that admits sharing goes through the shared body.
    AlwaysShare,
    /// A shareable instance is specialized when its generic body has at
    /// most this many statements ([`statement_count`]), and goes through
    /// the shared body otherwise.
    Threshold(usize),
}

impl Specialization {
    /// How an instance of a generic function is compiled.
    /// A function forced by [`Cx::constraints`] is compiled once per argument whatever
    /// the policy. So is an instance at a slice, text, or a struct around
    /// one: a shared body holds a place of its parameter's type as one
    /// address, and such a place is an address and a length.
    pub(crate) fn compile(self, cx: &Cx<'_>, inst: &Instance) -> Compile {
        let name = inst.name.as_str();
        if cx.forced(name) || inst.types.iter().any(|t| cx.descriptor(t).unwrap_or(true)) {
            return Compile::Specialized;
        }
        match self {
            Specialization::AlwaysSpecialize => Compile::Specialized,
            Specialization::AlwaysShare => Compile::Shared,
            Specialization::Threshold(n) => match cx.body(name) {
                Some(body) if statement_count(&body) > n => Compile::Shared,
                _ => Compile::Specialized,
            },
        }
    }
}

/// The number of statements in a body: every statement form counts one,
/// with the statements nested in it.
pub fn statement_count(s: &c::Stmt) -> usize {
    let mut count = 0;
    c::erase::statements(s, |_, _| count += 1);
    count
}

/// Erase a checked chapter 13 program for `target`, specializing every
/// generic function.
pub fn erase(
    checked: &Checked13<'_>,
    target: proverb_target::Target,
    threads: usize,
) -> Result<Program> {
    erase_with(checked, target, Specialization::AlwaysSpecialize, threads)
}

/// Erase a checked chapter 13 program for `target`, compiling each instance
/// of a generic
/// function as `policy` says, and lowering functions on `threads` threads
/// (0: as many as the machine has). The output is the same for every thread
/// count.
pub fn erase_with(
    checked: &Checked13<'_>,
    target: proverb_target::Target,
    policy: Specialization,
    threads: usize,
) -> Result<Program> {
    Erasure::new(checked, target, policy)?.collect(threads)
}

/// Source publication is a link decision. Neither the kernel nor an
/// independently lowered body needs the public name of a declaration.
#[derive(Default, serde::Serialize, serde::Deserialize)]
#[serde(default)]
pub struct Foreign {
    /// Canonical names of C functions and their external spellings.
    pub functions: std::collections::BTreeMap<String, String>,
    /// C layouts, including ones reachable only through a header.
    pub structs: Vec<(String, Option<String>)>,
    pub aliases: Vec<(String, c::Ty)>,
    pub header: crate::Header,
}

#[cfg(test)]
mod tests;
