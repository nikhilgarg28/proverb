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
mod mentions;
pub use live::{Extent, LibraryInstances, LinkedPatch, LiveSession, PendingRevision, Revision};
mod request;
pub use request::{DataKey, DataRef, DataRequest, Erasure, LocalBody, LocalData, Request, Roots};
pub use ty::{Chosen, ClosedType, RTy as RuntimeType, RTyKind as RuntimeTypeKind};
mod ty;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::List;
use proverb_core::chapter13::lookup::declared;
use proverb_core::intern::{FxMap, FxSet, Interned, Interner, Name};
use std::sync::Arc;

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
    functions: c::check::FunctionPositions,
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
        let (reused, functions) = session.check_indexed(st, program, threads)?;
        Ok((
            Self {
                st,
                program,
                functions,
            },
            reused,
        ))
    }

    pub fn new(st: &'p mut proverb_store::terms::Store, program: &'p c::Program) -> Result<Self> {
        let functions = c::check::check_indexed(st, program, None, 1).map_err(rejected)?;
        Ok(Checked13 {
            st,
            program,
            functions,
        })
    }

    /// Recheck a serialized program. Supplied proofs must stand on
    /// their own, without elaboration or a search for missing terms.
    pub fn verifying_parallel(
        st: &'p mut proverb_store::terms::Store,
        program: &'p c::Program,
        library: Option<&c::kernel::LibraryKernel>,
        threads: usize,
    ) -> std::result::Result<Self, c::error::CoreError> {
        let functions = c::check::check_indexed(st, program, library, threads)?;
        Ok(Self {
            st,
            program,
            functions,
        })
    }

    /// Check a program whose holes elaboration's `search` fills, and write
    /// what each resolved to in (`elab.hole`): the program left is checked
    /// too.
    pub fn filling(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
    ) -> std::result::Result<Self, c::error::CoreError> {
        Self::filling_after(st, program, search, None)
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
        Self::filling_parallel(st, program, search, c::check::Passes::Two, library, 1)
    }

    /// As filling_after, with a bounded worker count for body checks and
    /// as many passes over each body as given.
    pub fn filling_parallel(
        st: &'p mut proverb_store::terms::Store,
        program: &'p mut c::Program,
        search: &dyn c::check::Search,
        passes: c::check::Passes,
        library: Option<&c::kernel::LibraryKernel>,
        threads: usize,
    ) -> std::result::Result<Self, c::error::CoreError> {
        let functions =
            c::check::check_and_fill_indexed(st, program, search, passes, library, threads)?;
        Ok(Checked13 {
            st,
            program,
            functions,
        })
    }

    /// The program that a check accepted and returned these positions for,
    /// read again.
    pub fn again(
        st: &'p proverb_store::terms::Store,
        program: &'p c::Program,
        functions: c::check::FunctionPositions,
    ) -> Self {
        assert!(functions.fits(program), "positions of another program");
        Checked13 {
            st,
            program,
            functions,
        }
    }

    pub fn program(&self) -> &'p c::Program {
        self.program
    }

    /// Where each of the program's functions is.
    pub fn functions(&self) -> &c::check::FunctionPositions {
        &self.functions
    }

    /// The target the program was checked for, with the pointer-sized C
    /// model, which Core does not state.
    pub fn target(&self) -> proverb_target::Target {
        use proverb_target::{Endian, PointerWidth, Target};
        let width = match self.program.pointer_width {
            Some(32) => PointerWidth::W32,
            _ => PointerWidth::W64,
        };
        Target {
            scalar_align: self.program.scalar_align,
            ..Target::new(
                width,
                if self.program.big_endian {
                    Endian::Big
                } else {
                    Endian::Little
                },
            )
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
    // Positions are meaningful only within a Core-validated ordered namespace.
    functions: c::check::FunctionPositions,
    track_reads: bool,
    /// The runtime statics, in declaration order: an IR static's index is
    /// its position here.
    pub(crate) statics: Vec<RuntimeStatic<'p>>,
    pub(crate) static_ids: FxMap<&'p str, usize>,
    /// Concrete ABI requirements and their dynamic callers.
    /// Read as it is asked. A live session keeps it from one revision to
    /// the next.
    constraints: std::sync::Mutex<body::Constraints>,
    specialization: Specialization,
    entries: Entries,
    /// The generic Rust code that the program can use.
    pub(crate) rust: Option<&'p crate::Rust>,
    /// How many functions the program begins with that were translated when
    /// its library was made. A program has them only where it reaches them.
    prebuilt: link::Prebuilt,
    /// Found when a body first calls a member with a default at a receiver
    /// that only its caller knows.
    overridden: std::sync::OnceLock<Arc<Overridden>>,
    /// [`Cx::may_misalign`], once it is asked for.
    may_misalign: std::sync::OnceLock<FxSet<Name>>,
    inline: std::sync::OnceLock<c::any::InlineParameters>,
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

/// The members with a default for which some implementation of their trait
/// names a function of its own: the trait and the member.
type Overridden = FxSet<(Name, Name)>;

impl<'p> Cx<'p> {
    fn overridden(&self) -> &Arc<Overridden> {
        self.overridden.get_or_init(|| {
            let traits = self.p.traits.iter().filter(|t| !t.defaults.is_empty());
            let traits: FxMap<&str, _> = traits.map(|t| (&*t.name, &t.defaults)).collect();
            let mut found = Overridden::default();
            for i in &self.p.impls {
                let Some(&defaults) = traits.get(&*i.r#trait) else {
                    continue;
                };
                for (member, _) in &i.members {
                    if c::kernel::lookup(defaults, member).is_some() {
                        found.insert((Name::new(&i.r#trait), Name::new(member)));
                    }
                }
            }
            Arc::new(found)
        })
    }

    fn forced(&self, name: &str) -> bool {
        let mut graph = self.constraints.lock().expect("sharing constraints");
        graph.demand(self, name)
    }

    /// A function's signature: declared, or the built-in tuple scope's
    /// (`Kernel.Program.sigOf`).
    pub(crate) fn signature(&self, name: &str) -> Option<std::borrow::Cow<'p, c::FnSig>> {
        match self.fn_id(name) {
            Some(i) => self.runtime_signature(i).map(std::borrow::Cow::Borrowed),
            None => self.built_in_signature(name).map(std::borrow::Cow::Owned),
        }
    }

    /// The signature of a built-in implementation's function: a tuple scope's,
    /// or that of the `drop` of a type that is `Discard`, which is the
    /// primitive `drop` with permissions that have no parts.
    pub(crate) fn built_in_signature(&self, name: &str) -> Option<c::FnSig> {
        if name != c::kernel::DISCARD_DROP {
            return self.tuple_scope_fn(name).map(|(s, _)| s);
        }
        let i = c::kernel::discard_impl(self.p, c::kernel::DISCARD_IMPL, None)?;
        let t = declared(&self.p.traits, &i.r#trait)?;
        let mut sig = (t.members.iter()).find(|m| m.1.drop_def)?.1.clone();
        let unit = || c::Ty::tuple(vec![]);
        for (at, q) in sig.params.iter_mut().enumerate() {
            q.1.1 = if at == 0 { i.ty.clone() } else { unit() };
        }
        if let c::FnResult::Owned { ty } = &mut sig.ret {
            *ty = match &*ty {
                c::Ty::Tuple { elems, .. } => c::Ty::tuple(elems.iter().map(|_| unit()).collect()),
                _ => unit(),
            };
        }
        sig.type_params = i.type_params;
        sig.intrinsic = Some(c::Intrinsic::Drop);
        Some(sig)
    }

    /// The implementation evidence names: declared, or a built-in one
    /// (`Kernel.Program.implNamed`).
    pub(crate) fn impl_named(&self, name: &str) -> Option<std::borrow::Cow<'p, c::Impl>> {
        use std::borrow::Cow;
        match declared(&self.p.impls, name) {
            Some(i) => Some(Cow::Borrowed(i)),
            None => c::kernel::tuple_scope_impl(self.p, name, None)
                .or_else(|| c::kernel::discard_impl(self.p, name, None))
                .map(Cow::Owned),
        }
    }

    /// The signature of a function whose calls are removed (`fn.erase`).
    pub(crate) fn erased_signature(&self, name: &str) -> Option<&'p c::FnSig> {
        let sig = &self.p.fns[self.fn_id(name)?].1;
        sig.erased.then_some(sig)
    }

    pub(crate) fn runtime_signature(&self, i: usize) -> Option<&'p c::FnSig> {
        let sig = &self.p.fns[i].1;
        (!sig.erased).then_some(sig)
    }

    /// A function's body: declared, or the built-in tuple scope's
    /// (`Kernel.Program.bodyOf`).
    pub(crate) fn body(&self, name: &str) -> Option<c::Reading<'p>> {
        match self.fn_id(name) {
            Some(_) => self.declared_body(name),
            None => self
                .tuple_scope_fn(name)
                .map(|(_, b)| c::Reading::Own(b.into())),
        }
    }

    /// `usize` of the target: the type of sizes, offsets and indexes.
    pub(crate) fn usize_rty(&self) -> ty::RTy {
        ty::RTy::size(self.target.pointer_width.bits(), false)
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
        let d = declared(&self.p.structs, name)?;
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
        functions: c::check::FunctionPositions,
    ) -> Result<Cx<'p>> {
        let mut cx = Cx {
            p,
            st,
            target,
            track_reads: false,
            functions,
            statics: vec![],
            static_ids: FxMap::default(),
            constraints: Default::default(),
            specialization: Specialization::AlwaysSpecialize,
            entries: Entries::All,
            rust: None,
            prebuilt: Default::default(),
            overridden: Default::default(),
            may_misalign: Default::default(),
            inline: Default::default(),
        };
        for decl in &p.statics {
            let storage = match decl.init.text() {
                Some(value) => ty::RTy::array(ty::RTy::int(8, false), value.len() as u64),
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
        let t = declared(&self.p.traits, &i.r#trait)?;
        let msig = c::kernel::lookup(&t.members, m)?;
        let parts: Vec<Ty> = i
            .type_params
            .iter()
            .map(|q| Ty::Param { name: q.name })
            .collect();
        // each component meets the trait by its parameter's one bound
        let met = |u: &Ty| c::Ev::Bound {
            recv: u.clone(),
            k: 0,
            via: List::new(),
        };
        let me = c::Ev::Impl {
            name: i.name.clone().into(),
            types: parts.clone().into(),
            indices: List::new(),
            reqs: parts.iter().map(met).collect(),
        };
        let closed = body::close_sig_ev_over(
            self,
            msig,
            &c::kernel::lead_at(t, vec![]),
            &vec![("Self".into(), i.ty.clone())],
            &vec![("Self".into(), vec![me])],
            &i.type_params,
        );
        let mut sig = c::FnSig {
            type_params: i.type_params.clone(),
            params: closed.params,
            ret: closed.ret,
            ..msig.clone()
        };
        let n = parts.len();
        // a component's associated type, its index erased
        let of = |name: &str, j: usize| Ty::Assoc {
            r#trait: i.r#trait.clone().into(),
            name: name.into(),
            args: vec![parts[j].clone()].into(),
            indices: List::new(),
            evidence: c::Evidence([met(&parts[j])].into()),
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
        // what the member is lent (`ops.using.needs`), after its scope and
        // what is held: each component gets its own part
        let own = if m == "enter" { 1 } else { 2 };
        let lent: Vec<(String, c::Mode)> = (sig.params.iter().skip(own))
            .map(|(x, (mode, _))| (x.clone(), *mode))
            .collect();
        // the member of component `j`, on its place
        let call = |j: usize, held: Option<Place>| RVal::Call {
            f: Target {
                callee: Callee::Member {
                    r#trait: i.r#trait.clone().into(),
                    args: vec![parts[j].clone()].into(),
                    m: m.into(),
                    indices: List::new(),
                },
                types: List::new(),
                indices: List::new(),
                evidence: [met(&parts[j])].into(),
            },
            args: std::iter::once(Arg::Shr {
                p: field(loc(&this), &j.to_string()),
            })
            .chain(held.map(|p| Arg::Val {
                o: Operand::Move { p },
            }))
            .chain(lent.iter().map(|(x, mode)| {
                let p = field(loc(x), &j.to_string());
                match mode {
                    c::Mode::Mut => Arg::Mut { p },
                    _ => Arg::Shr { p },
                }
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
            let [_, (held, _), ..] = sig.params.as_slice() else {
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
#[derive(Debug, Clone, Eq)]
pub(crate) struct Instance {
    pub(crate) name: Name,
    pub(crate) types: c::List<c::Ty>,
    pub(crate) key: Key,
    /// The evidence for each bound of its type parameters at `types`
    /// (`core.check.evidence`): by it a member call picks its function and
    /// a projection its type. The key names it where the types do not decide
    /// it ([`Chosen`]).
    pub(crate) evidence: c::List<c::Ev>,
}

/// Lowering the same instance gives the same function, so the evidence in its
/// types counts too.
impl PartialEq for Instance {
    fn eq(&self, other: &Self) -> bool {
        let all = |i: &Self| (i.name, i.key);
        all(self) == all(other)
            && c::exactly(|| self.types == other.types && self.evidence == other.evidence)
    }
}

impl Instance {
    fn new(
        name: &str,
        types: impl Into<c::List<c::Ty>>,
        evidence: impl Into<c::List<c::Ev>>,
        key: impl Into<Key>,
    ) -> Self {
        Self {
            name: name.into(),
            types: types.into(),
            key: key.into(),
            evidence: evidence.into(),
        }
    }

    /// The names of the declarations that it is an instance at, or of, and
    /// of the implementations that it picks functions by.
    fn names(&self, each: mentions::Visit<'_>) {
        self.types.iter().for_each(|t| ty::names(t, each));
        self.evidence
            .iter()
            .for_each(|e| ty::evidence_names(e, each));
        match &*self.key {
            InstanceKey::Thunk { r#trait: name, .. }
            | InstanceKey::Entry { r#trait: name, .. }
            | InstanceKey::Uncalled { r#trait: name, .. }
            | InstanceKey::SharedNamedGlue(name, _) => each(name),
            // Their types are among those of the instance.
            InstanceKey::Function { .. }
            | InstanceKey::Shared(_)
            | InstanceKey::Glue(_)
            | InstanceKey::RecordDrop(_)
            | InstanceKey::EnumLayout
            | InstanceKey::CResult { .. }
            | InstanceKey::ForeignCall(_)
            | InstanceKey::Rust { .. }
            | InstanceKey::RustDrop(_)
            | InstanceKey::RustUses { .. }
            | InstanceKey::SharedTupleGlue(_)
            | InstanceKey::SharedArrayGlue(_) => {}
        }
    }
}

/// A runtime symbol, independent of display syntax, discovery order,
/// store IDs and the position of a method in its table. An adapter and
/// a specialized definition implement the same externally callable symbol.
/// Artifact validity also depends on policy, layout and the checked inputs.
#[derive(Debug, PartialEq, Eq, Hash, serde::Serialize)]
pub enum InstanceKey {
    Function {
        name: Name,
        arguments: Vec<RuntimeType>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        chosen: Vec<Chosen>,
    },
    Shared(Name),
    /// A closed receiver and the exact type arguments used in dispatch.
    /// The bound's logical indices do not select a runtime implementation.
    Thunk {
        r#trait: Name,
        member: Name,
        receiver: ClosedType,
        arguments: Arc<[u8]>,
    },
    /// The entry of a member in the tables of every type at which its shared
    /// body `function` implements it.
    Entry {
        r#trait: Name,
        member: Name,
        function: Name,
    },
    /// The entry of a member that nothing in the program calls through a
    /// table. One per member stands in every table of the trait.
    Uncalled {
        r#trait: Name,
        member: Name,
    },
    Glue(ClosedType),
    /// None is the common entry of records with no cleanup.
    RecordDrop(Option<ClosedType>),
    /// What computes the layout of an enum of a type that only a run knows.
    EnumLayout,
    /// A struct or enum and its const arguments.
    SharedNamedGlue(Name, Vec<u64>),
    SharedTupleGlue(usize),
    SharedArrayGlue(u64),
    /// What foreign code calls for an exported function whose result C sees
    /// as a struct (`foreign.result`).
    CResult {
        name: Name,
        arguments: Vec<RuntimeType>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        chosen: Vec<Chosen>,
    },
    /// The call through a pointer of this `extern fn` type.
    ForeignCall(ClosedType),
    /// The function of Rust that a generic import is at these arguments.
    Rust {
        name: Name,
        arguments: Vec<RuntimeType>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        chosen: Vec<Chosen>,
    },
    /// What Rust calls to drop a value of this type.
    RustDrop(ClosedType),
    /// What Rust calls to use an implementation that the program has of one of
    /// Rust's traits: the function of the bridge that does it, by addresses.
    RustUses {
        name: Name,
        arguments: Vec<RuntimeType>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        chosen: Vec<Chosen>,
    },
}

/// The one copy of a key, by which instances are compared.
pub type Key = Interned<InstanceKey>;

impl From<InstanceKey> for Key {
    fn from(key: InstanceKey) -> Self {
        static KEYS: Interner<InstanceKey> = Interner::new();
        KEYS.intern(key)
    }
}

/// A digest of the written form of `value`. The hash takes that as a whole:
/// it is slow at the many small parts in which it is written.
fn digest(context: &str, value: &impl serde::Serialize) -> [u8; 32] {
    let text = serde_json::to_vec(value).expect("a key is a serializable tree");
    blake3::derive_key(context, &text)
}

impl InstanceKey {
    fn root(name: &str) -> Self {
        Self::Function {
            name: name.into(),
            arguments: vec![],
            chosen: vec![],
        }
    }
    /// The same identity before discovery, after linking and in packed IR.
    pub fn symbol(&self) -> [u8; 32] {
        if let Self::Function {
            name, arguments, ..
        } = self
            && arguments.is_empty()
        {
            return crate::ir::source_symbol(name);
        }
        // A tagged tree of ordered fields, with neither arena indices nor
        // maps.
        digest("proverb generated instance v1", self)
    }

    /// The runtime types shown in its name, and the implementations.
    fn displayed_arguments(&self) -> (&[RuntimeType], &[Chosen]) {
        match self {
            Self::Function {
                arguments, chosen, ..
            }
            | Self::CResult {
                arguments, chosen, ..
            }
            | Self::Rust {
                arguments, chosen, ..
            }
            | Self::RustUses {
                arguments, chosen, ..
            } => (arguments, chosen),
            // Trait arguments already appear in the display label.
            Self::Thunk { receiver: t, .. } => t.parts(),
            Self::Glue(t)
            | Self::RecordDrop(Some(t))
            | Self::ForeignCall(t)
            | Self::RustDrop(t) => t.parts(),
            _ => (&[], &[]),
        }
    }
}

/// A static the lowered function refers to by the key the linker makes it
/// from: a trait's member table, a type record, or what a shared body is told of
/// an enum, at a concrete type.
///
/// A member table is of a trait at its arguments (`Join<u32>` at `u32`): the
/// implementation its entries run is the one at the receiver and those
/// arguments (`core.check.trait`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Table {
    Members(Arc<c::Bound>),
    Record,
    Enum,
}

/// What the name of the function that foreign code calls has behind the name
/// of the function that it calls ([`InstanceKey::CResult`]).
pub(crate) const C_RESULT: &str = "<result>";

/// The name of every call through a pointer to foreign code
/// ([`InstanceKey::ForeignCall`]).
pub(crate) const FOREIGN_CALL: &str = "$call";

/// What the name of a function of Rust has behind the name of the import
/// ([`InstanceKey::Rust`]).
pub(crate) const RUST: &str = "<rust>";

/// The name of every function by which Rust drops a value
/// ([`InstanceKey::RustDrop`]).
pub(crate) const RUST_DROP: &str = "$drop.rust";

/// What the name of a function by which Rust uses an implementation has behind
/// that of the function of the bridge ([`InstanceKey::RustUses`]).
pub(crate) const RUST_USES: &str = "<rust uses>";

impl Table {
    /// The names of the declarations that the one for `receiver` is made
    /// from, by this evidence for the trait.
    fn names(&self, receiver: &ClosedType, evidence: &[c::Ev], each: mentions::Visit<'_>) {
        receiver.names(each);
        evidence.iter().for_each(|e| ty::evidence_names(e, each));
        if let Table::Members(bound) = self {
            each(&bound.r#trait);
            bound.args.iter().for_each(|t| ty::names(t, each));
        }
    }
}

/// The name of the drop entry of the records of types with no cleanup.
pub(crate) const RECORD_DROP_NONE: &str = "$drop.none";

/// The name of the function that computes the layout of an enum.
pub(crate) const ENUM_LAYOUT: &str = "$layout.enum";

/// The prefix of the name of a constructor's shared glue.
pub(crate) const SHARED_GLUE: &str = "$drop.shared";

/// The name of the drop entry of a concrete type's record.
pub(crate) const RECORD_DROP: &str = "$drop.record";

/// The name of every drop glue instance; `$` keeps it apart from source
/// names, and its type argument tells the instances apart.
pub(crate) const GLUE: &str = "$drop";

pub(crate) fn trait_decl<'p>(cx: &Cx<'p>, r#trait: &str) -> Result<&'p c::TraitDecl> {
    declared(&cx.p.traits, r#trait)
        .ok_or_else(|| unsupported("a trait the program does not declare"))
}

/// The traits whose member tables a shared body takes for the type
/// parameter `p`: each bound and, transitively, its supertraits, first
/// occurrence first (`Kernel.Program.boundClosure`).
pub(crate) fn bound_tables(cx: &Cx<'_>, p: &c::TyParam) -> Vec<c::Name> {
    bound_refs(cx, p).into_iter().map(|b| b.r#trait).collect()
}

/// The bounds whose member tables a shared body takes for the type
/// parameter `p`, as [`bound_tables`] lists them, each with its trait's
/// arguments over the declaration's type parameters. Multiple paths to the
/// same runtime application share one slot. Logical indices and associated
/// equalities constrain the implementation but do not select it.
pub(crate) fn bound_refs(cx: &Cx<'_>, p: &c::TyParam) -> Vec<c::Bound> {
    let impls = c::kernel::Impls::new(cx.p, &[]);
    let me = c::Ty::Param { name: p.name };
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
        r#trait: b.r#trait,
        args: b.args.iter().map(close).collect(),
        indices: b.indices.clone(),
        bindings: b.bindings.iter().map(|(n, t)| (*n, close(t))).collect(),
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
) -> Result<Vec<&'p (c::Name, c::FnSig)>> {
    let decl = trait_decl(cx, r#trait)?;
    Ok(decl.members.iter().filter(|(_, s)| !s.erased).collect())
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

/// Which entries of a trait's member tables are compiled.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Entries {
    /// Every member of the trait at every type with a table. The Lean
    /// model of erasure builds these tables.
    All,
    /// The members that some body of the program calls through a table.
    /// Any other entry aborts, and nothing reads it. A member goes without
    /// a table if every implementation leaves it to the trait's default:
    /// what runs is that function, whatever the receiver.
    Called,
}

/// What erasure may choose without changing what the program does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Policy {
    pub specialization: Specialization,
    pub entries: Entries,
}

/// The program as the Lean model erases it.
impl From<Specialization> for Policy {
    fn from(specialization: Specialization) -> Self {
        Self {
            specialization,
            entries: Entries::All,
        }
    }
}

impl Cx<'_> {
    /// Whether calls of the function `name`, declared `sig`, at these type
    /// arguments run its one shared body. A call passes that body what it
    /// needs to know of the type arguments, so it is another call than one of
    /// a specialized instance. Only where a function of the instance's own
    /// signature is needed, as for its address, an adapter calls the shared
    /// body.
    ///
    /// A function forced by [`Cx::constraints`] is compiled once per argument
    /// whatever the policy, and so is one without type parameters, whose
    /// instances differ only in the lengths of arrays. So is an instance at a
    /// slice, text, or a struct around one: a shared body holds a place of
    /// its parameter's type as one address, and such a place is an address
    /// and a length. A primitive operation has no body.
    pub(crate) fn shares(
        &self,
        name: &str,
        sig: &c::FnSig,
        types: &[c::Ty],
        evidence: &[c::Ev],
    ) -> bool {
        self.shares_any(name, sig)
            && self.fits_shared(&sig.type_params, types, evidence)
            && !self.lends_apart(sig, types, evidence)
    }

    /// Whether a shared body can have `types` for `params`, whose bounds they
    /// meet by `evidence`. The body also holds places of their associated
    /// types: a closure that borrows a slice has one that is the slice.
    pub(crate) fn fits_shared(
        &self,
        params: &[c::TyParam],
        types: &[c::Ty],
        evidence: &[c::Ev],
    ) -> bool {
        if types.iter().any(|t| self.has_descriptor(t)) {
            return false;
        }
        if !params.iter().any(|p| self.brings_slices(&p.bounds)) {
            return true;
        }
        let Ok(s) = ty::bind(params, types) else {
            return false;
        };
        let evs = c::kernel::evidence_for(params, evidence);
        params.iter().zip(types).all(|(p, t)| {
            let own = c::kernel::lookup(&evs, p.name.as_str()).map_or(&[][..], |own| own);
            bound_refs(self, p).iter().all(|b| {
                let Ok(decl) = trait_decl(self, &b.r#trait) else {
                    return false;
                };
                if decl.maybe_linear_assocs.is_empty() {
                    return true;
                }
                let e: Vec<_> = self.brought_ev(p, own, b).into_iter().collect();
                let b = bound_at(self, b, params, &s, &evs, &[]);
                (decl.maybe_linear_assocs.iter())
                    .all(|a| !self.has_descriptor(&data::assoc_at(self, &b, t, &e, a)))
            })
        })
    }

    /// Whether one of these traits, or of their supertraits, has an associated
    /// type that can be a slice: one declared `?Discard`.
    fn brings_slices(&self, bounds: &[c::Bound]) -> bool {
        bounds.iter().any(|b| {
            trait_decl(self, &b.r#trait).is_ok_and(|decl| {
                !decl.maybe_linear_assocs.is_empty() || self.brings_slices(&decl.supers)
            })
        })
    }

    /// Whether the instance borrows a tuple of places that its caller may hold
    /// apart: a `Merged`, or what an implementation says that a member borrows
    /// (`gen.trait.perm.modes`), or a tuple with a cell in it, which is never
    /// at two places (`cell.holds`). A shared body takes the address of one
    /// tuple, and copying the places into one would make two places of each.
    fn lends_apart(&self, sig: &c::FnSig, types: &[c::Ty], evidence: &[c::Ev]) -> bool {
        self.lends_apart_in(vec![], sig, types, evidence)
    }

    /// [`Self::lends_apart`] of a trait's member, whose trait's own parameters
    /// are bound in `outer`.
    pub(crate) fn lends_apart_in(
        &self,
        outer: ty::Subst,
        sig: &c::FnSig,
        types: &[c::Ty],
        evidence: &[c::Ev],
    ) -> bool {
        let Ok(own) = ty::bind(&sig.type_params, types) else {
            return false;
        };
        let mut s = outer;
        s.extend(own);
        let evs = c::kernel::evidence_for(&sig.type_params, evidence);
        sig.params.iter().any(|(_, (mode, t))| {
            let parts = *mode != c::Mode::Val
                && (matches!(t, c::Ty::Assoc { .. })
                    || ty::any_component(t, &|t| matches!(t, c::Ty::Param { .. })))
                && match self.close_ev(t, &s, &evs, &sig.type_params, &[]) {
                    whole @ c::Ty::Tuple { .. } if self.holds_cell(&whole) => true,
                    c::Ty::Tuple { elems, .. } if matches!(t, c::Ty::Assoc { .. }) => {
                        (elems.iter()).any(|t| self.rty(t).is_ok_and(|t| t.is_runtime()))
                    }
                    _ => false,
                };
            parts || self.may_overlap(t, &s, &evs, &sig.type_params)
        })
    }

    /// Whether a place of this type, or of a part of this tuple of places, is
    /// held as a descriptor.
    fn has_descriptor(&self, t: &c::Ty) -> bool {
        match t {
            c::Ty::Tuple { elems, .. } => elems.iter().any(|t| self.has_descriptor(t)),
            _ => self.descriptor(t).unwrap_or(true),
        }
    }

    /// [`Cx::shares`] at any type arguments that [`Cx::fits_shared`] holds
    /// for.
    pub(crate) fn shares_any(&self, name: &str, sig: &c::FnSig) -> bool {
        if sig.type_params.is_empty() || sig.intrinsic.is_some() {
            return false;
        }
        let by_policy = match self.specialization {
            Specialization::AlwaysSpecialize => false,
            Specialization::AlwaysShare => true,
            Specialization::Threshold(n) => self
                .body(name)
                .is_some_and(|body| statement_count(&body) > n),
        };
        by_policy && !self.forced(name)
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
    policy: impl Into<Policy>,
    threads: usize,
) -> Result<Program> {
    Erasure::new(checked, target, policy)?.collect(threads)
}

/// Source publication is a link decision. Neither the kernel nor an
/// independently lowered body needs the public name of a declaration.
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
#[serde(default)]
pub struct Foreign {
    /// Canonical names of C functions and their external spellings.
    pub functions: std::collections::BTreeMap<String, String>,
    /// C layouts, including ones reachable only through a header.
    pub structs: Vec<(String, Option<String>)>,
    pub aliases: Vec<(c::Name, c::Ty)>,
    pub header: crate::Header,
}

impl Foreign {
    /// Whether C sees nothing of the program.
    pub fn is_empty(&self) -> bool {
        let Self {
            functions,
            structs,
            aliases,
            // It only describes the others.
            header: _,
        } = self;
        functions.is_empty() && structs.is_empty() && aliases.is_empty()
    }
}

#[cfg(test)]
mod tests;
