//! Checked core → typed runtime IR. Nothing here knows about C.

pub mod chapter13;
mod dictionary;
pub mod ir;
mod lower;

pub use ir::*;
use proverb_core::{self as core, intern::FxMap};
use serde::Serialize;
use std::fmt;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ErrorKind {
    Rejected,
    Unsupported,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Error {
    pub kind: ErrorKind,
    pub function: Option<String>,
    pub message: String,
    /// The statement of `function`'s chapter 13 body the error is at, as
    /// `CoreError.path` locates one: `[n]` is the `n`th statement of the
    /// body's chain, `[n, i, ..]` the rest of the path in the `i`th chain
    /// statement `n` holds. Empty when the error is not at a statement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<u32>,
}

impl Error {
    pub(crate) fn new(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Unsupported,
            function: None,
            path: vec![],
            message: message.into(),
        }
    }
}
impl Error {
    /// The error as one raised in the `i`th nested chain of the statement
    /// at the front of its path.
    pub(crate) fn child(mut self, i: u32) -> Self {
        self.path.splice(0..0, [0, i]);
        self
    }

    /// An error raised by a statement itself.
    pub(crate) fn here(mut self) -> Self {
        if self.path.is_empty() {
            self.path.push(0);
        }
        self
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(name) = &self.function {
            write!(f, "{name}: ")?;
        }
        f.write_str(&self.message)
    }
}
impl std::error::Error for Error {}
type Result<T> = std::result::Result<T, Error>;

/// The constructor is the checking boundary. The immutable source cannot
/// change while this value exists. Preparation never trusts fixture metadata.
pub struct Checked<'p> {
    source: &'p core::Program,
    lowering: Option<LoweringInput<'p>>,
}

/// Runtime layout recipes. Unlike `Checked`, these are not independent core
/// programs: generic compilation may insert adapter skeletons here. This
/// private type can never be used as a checking or executable-entry deed.
struct LoweringInput<'p> {
    source: &'p core::Program,
    pub(crate) program: Program,
    pub(crate) types: FxMap<Type, TypeId>,
    pub(crate) structs: FxMap<&'p str, usize>,
    pub(crate) enums: FxMap<&'p str, usize>,
    pub(crate) functions: FxMap<&'p str, usize>,
}

impl<'p> Checked<'p> {
    /// The immutable source whose core obligations were checked.
    pub fn source(&self) -> &'p core::Program {
        self.source
    }

    pub fn new(source: &'p core::Program) -> Result<Self> {
        Self::after_check(source, core::check_program(source))
    }

    /// The specialized artifact holds the checked, immutable input and owns
    /// its rechecked output, including premises carried from the input ledger.
    pub fn from_specialized(
        source: &'p core::generics::specialize::Specialized<'_>,
    ) -> Result<Self> {
        Self::after_check(source.program(), Ok(()))
    }

    pub fn with_memo(
        source: &'p core::Program,
        threads: usize,
        memo: &mut core::check_memo::CheckMemo,
    ) -> Result<Self> {
        Self::after_check(
            source,
            core::check::check_program_with_memo(source, threads, memo),
        )
    }

    fn after_check(source: &'p core::Program, result: core::check::Chk<()>) -> Result<Self> {
        result.map_err(|e| Error {
            kind: ErrorKind::Rejected,
            function: None,
            message: format!("core rejected the program: {e}"),
            path: vec![],
        })?;
        if !source.generics.is_empty() {
            return Ok(Self {
                source,
                lowering: None,
            });
        }
        Ok(Self {
            source,
            lowering: Some(LoweringInput::prepare(source)?),
        })
    }
}

impl<'p> LoweringInput<'p> {
    // Only erasure's generic compiler uses this on layout/operation recipes
    // derived from immutable checked original core. These recipes are not
    // independent source declarations and confer no additional authority.
    fn prepare(source: &'p core::Program) -> Result<Self> {
        let mut c = Self {
            source,
            program: Program::default(),
            types: FxMap::default(),
            structs: FxMap::default(),
            enums: FxMap::default(),
            functions: FxMap::default(),
        };
        for (i, d) in source.structs.iter().enumerate() {
            if c.structs.insert(&d.name, i).is_some() {
                return Err(Error::new("duplicate struct declaration"));
            }
        }
        for (i, d) in source.enums.iter().enumerate() {
            if c.enums.insert(&d.name, i).is_some() || c.structs.contains_key(d.name.as_str()) {
                return Err(Error::new("duplicate type declaration"));
            }
        }
        for (i, d) in source.fns.iter().enumerate() {
            if c.functions.insert(&d.name, i).is_some() {
                return Err(Error::new("duplicate function declaration"));
            }
        }
        c.intern(Type::U32);
        c.intern(Type::Bool);
        c.intern(Type::Unit);
        for bits in [8, 16, 32, 64] {
            for signed in [false, true] {
                if bits != 32 || signed {
                    c.intern(Type::Integer { bits, signed });
                }
            }
        }
        for (i, d) in source.structs.iter().enumerate() {
            c.intern(Type::Struct(i));
            let mut fields = Vec::new();
            for (name, ty) in &d.fields {
                if let Some(ty) = c.add_type(ty)? {
                    fields.push(Field {
                        name: name.clone(),
                        ty,
                    });
                }
            }
            c.program.structs.push(Struct {
                name: d.name.clone(),
                linkage: d.linkage.clone(),
                copy: d.copy,
                discard: d.plain,
                has_erased_fields: fields.len() != d.fields.len() || !d.invariants.is_empty(),
                fields,
            });
        }
        for (i, d) in source.enums.iter().enumerate() {
            c.intern(Type::Enum(i));
            let mut variants = Vec::new();
            for (name, fields) in &d.variants {
                let fields = fields
                    .iter()
                    .map(|t| c.add_type(t))
                    .collect::<Result<Vec<_>>>()?;
                variants.push(Variant {
                    name: name.clone(),
                    fields: fields.into_iter().flatten().collect(),
                });
            }
            c.program.enums.push(Enum {
                name: d.name.clone(),
                linkage: d.linkage.clone(),
                variants,
                untagged: false,
            });
        }
        c.program.target = source.target;
        for (name, ty) in &source.type_exports {
            let ty = c.add_type(ty)?;
            c.program.type_exports.push((name.clone(), ty));
        }
        for d in &source.statics {
            if d.ty == core::Ty::Str {
                let core::Term::Bytes(text) = &d.init else {
                    return Err(Error::new("a text static needs a UTF-8 literal"));
                };
                c.add_type(&d.ty)?;
                let element = c.types[&Type::Integer {
                    bits: 8,
                    signed: false,
                }];
                let ty = c.intern(Type::Array(element, text.len() as u64));
                let init = text
                    .bytes()
                    .map(|byte| Operand::Integer {
                        bits: 8,
                        signed: false,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                    .collect();
                c.program.statics.push(Static {
                    name: d.name.clone(),
                    ty,
                    init,
                });
                continue;
            }
            let ty = c
                .add_type(&d.ty)?
                .ok_or_else(|| Error::new("logical static"))?;
            let terms = static_elements(&d.init).unwrap_or_else(|| vec![d.init.clone()]);
            let init = terms
                .iter()
                .map(|t| match t {
                    core::Term::Nat(n) => Ok(Operand::U32(
                        (*n).try_into()
                            .map_err(|_| Error::new("static outside u32"))?,
                    )),
                    core::Term::Bool(b) => Ok(Operand::Bool(*b)),
                    _ => Err(Error::new("unsupported static initializer")),
                })
                .collect::<Result<_>>()?;
            c.program.statics.push(Static {
                name: d.name.clone(),
                ty,
                init,
            });
        }
        for f in &source.fns {
            for p in &f.params {
                c.add_type(&p.ty)?;
            }
            c.add_type(&f.ret)?;
            if let Some(b) = &f.body {
                c.collect(b)?;
            }
        }
        Ok(c)
    }

    fn intern(&mut self, ty: Type) -> TypeId {
        if let Some(id) = self.types.get(&ty) {
            return *id;
        }
        let id = TypeId(self.program.types.len());
        self.program.types.push(ty.clone());
        self.types.insert(ty, id);
        id
    }
    /// Runtime bindings for the model's trusted, monomorphic lifetime library.
    /// They have the same representation as legacy Ref: one pointer, no key.
    fn model_view(&self, n: &str) -> Option<(core::Ty, bool)> {
        let (suffix, pointer) =
            if let Some(s) = n.strip_prefix("RefMut_").or_else(|| n.strip_prefix("Ref_")) {
                (s, true)
            } else {
                let s = n
                    .strip_prefix("LendingMut_")
                    .or_else(|| n.strip_prefix("Lending_"))?;
                (s, false)
            };
        let f = self.source.fn_(&format!("lend.{suffix}"))?;
        if f.body.is_some()
            || f.params.len() != 1
            || f.params[0].mode != core::Mode::Shr
            || f.ret_mode != core::Mode::Shr
        {
            return None;
        }
        if f.ret
            != core::Ty::Indexed(
                format!("Lending_{suffix}"),
                f.lparams
                    .iter()
                    .map(|k| core::Term::Var(k.clone()))
                    .collect(),
            )
        {
            return None;
        }
        Some((f.params[0].ty.clone(), pointer))
    }
    fn type_node(&self, t: &core::Ty) -> Result<Option<Type>> {
        Ok(Some(match t {
            core::Ty::Int(32) | core::Ty::TargetInt(32, false) => Type::U32,
            core::Ty::TargetInt(bits, signed) if matches!(bits, 32 | 64) => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            core::Ty::Bool => Type::Bool,
            core::Ty::Char => Type::Char,
            core::Ty::Float(w) => Type::Float(*w),
            core::Ty::Unit => Type::Unit,
            core::Ty::Perm(..) => return Ok(None),
            core::Ty::Indexed(n, _) if self.model_view(n).is_some() => {
                let (t, ptr) = self.model_view(n).unwrap();
                let id = self
                    .ty(&t)?
                    .ok_or_else(|| Error::new("logical lifetime referent"))?;
                if ptr {
                    Type::Pointer(id)
                } else {
                    self.program.types[id.0].clone()
                }
            }
            core::Ty::Array(t, n) => Type::Array(
                self.ty(t)?
                    .ok_or_else(|| Error::new("logical array element"))?,
                *n,
            ),
            core::Ty::Str => Type::Slice(
                self.types[&Type::Integer {
                    bits: 8,
                    signed: false,
                }],
            ),
            core::Ty::Slice(t) => Type::Slice(
                self.ty(t)?
                    .ok_or_else(|| Error::new("logical slice element"))?,
            ),
            core::Ty::FnPtr(ps, ret) => Type::FnPtr(
                ps.iter()
                    .map(|(m, t)| {
                        Ok((
                            match m {
                                core::Mode::Val => Mode::Value,
                                core::Mode::Shr => Mode::Shared,
                                core::Mode::Mut => Mode::Mutable,
                            },
                            self.ty(t)?
                                .ok_or_else(|| Error::new("logical fn argument"))?,
                        ))
                    })
                    .collect::<Result<_>>()?,
                self.ty(ret)?
                    .ok_or_else(|| Error::new("logical fn result"))?,
            ),
            core::Ty::Named(n) | core::Ty::Indexed(n, _) => {
                if let Some(i) = self.structs.get(n.as_str()) {
                    Type::Struct(*i)
                } else if let Some(i) = self.enums.get(n.as_str()) {
                    Type::Enum(*i)
                } else {
                    return Err(Error::new(format!("unsupported runtime type {n}")));
                }
            }
            core::Ty::Ptr(t) | core::Ty::Ref(_, _, t) => {
                Type::Pointer(self.ty(t)?.ok_or_else(|| {
                    Error::new(
                        "a pointer to a logical type is outside core format 0's runtime fragment",
                    )
                })?)
            }
            core::Ty::Int(bits) | core::Ty::SInt(bits)
                if matches!(bits, 8 | 16 | 32 | 64 | 128) =>
            {
                Type::Integer {
                    bits: *bits,
                    signed: matches!(t, core::Ty::SInt(_)),
                }
            }
            _ => {
                return Err(Error::new(format!(
                    "runtime representation is not implemented for {t:?}"
                )));
            }
        }))
    }
    fn add_type(&mut self, t: &core::Ty) -> Result<Option<TypeId>> {
        if let core::Ty::Indexed(n, _) = t
            && let Some((t, _)) = self.model_view(n)
        {
            self.add_type(&t)?;
        }
        if let core::Ty::FnPtr(ps, ret) = t {
            for (_, t) in ps {
                self.add_type(t)?;
            }
            self.add_type(ret)?;
        }
        if let core::Ty::Ptr(t)
        | core::Ty::Ref(_, _, t)
        | core::Ty::Array(t, _)
        | core::Ty::Slice(t) = t
        {
            self.add_type(t)?;
        }
        let node = self.type_node(t)?;
        Ok(node.map(|n| self.intern(n)))
    }
    pub(crate) fn ty(&self, t: &core::Ty) -> Result<Option<TypeId>> {
        self.type_node(t)?
            .map(|n| {
                self.types
                    .get(&n)
                    .copied()
                    .ok_or_else(|| Error::new("runtime type was not prepared"))
            })
            .transpose()
    }
    fn collect(&mut self, s: &core::Stmt) -> Result<()> {
        match s {
            core::Stmt::Var(_, core::Ty::Named(n)) if n == "_" => (),
            core::Stmt::Var(_, t) => {
                self.add_type(t)?;
            }
            core::Stmt::Assign(_, core::RVal::Prim(_, a, b)) => {
                // A comparison of literals declares only a Bool result.
                // Prepare its wide operand types even without wide locals.
                for operand in [a, b] {
                    if let core::Operand::Integer(128, signed, _) = operand {
                        self.intern(Type::Integer {
                            bits: 128,
                            signed: *signed,
                        });
                    }
                }
            }
            core::Stmt::Block(ss) => {
                for s in ss {
                    self.collect(s)?;
                }
            }
            core::Stmt::Ite(_, a, b) => {
                self.collect(a)?;
                self.collect(b)?;
            }
            core::Stmt::CaseE(_, arms) | core::Stmt::CasePlace(_, _, arms) => {
                for a in arms {
                    self.collect(&a.body)?;
                }
            }
            core::Stmt::Loop(_, b) => self.collect(b)?,
            _ => (),
        }
        Ok(())
    }
}

/// Deterministic parallel mapping shared by erasure and code generation.
/// Each item owns its result. Locks are held only to publish completed work.
pub fn map_items<T: Send>(count: usize, threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let out: Vec<_> = (0..count).map(|_| Mutex::new(None)).collect();
    let worker = || loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= count {
            break;
        }
        let value = f(i);
        *out[i].lock().unwrap() = Some(value);
    };
    let n = if threads == 0 {
        std::thread::available_parallelism().map_or(1, usize::from)
    } else {
        threads
    };
    std::thread::scope(|s| {
        for _ in 1..n.min(count) {
            s.spawn(worker);
        }
        worker();
    });
    out.into_iter()
        .map(|x| x.into_inner().unwrap().unwrap())
        .collect()
}

pub fn erase(checked: &Checked<'_>, threads: usize) -> Result<Program> {
    if !checked.source.generics.is_empty() {
        return dictionary::compile(checked, threads);
    }
    erase_monomorphic(
        checked
            .lowering
            .as_ref()
            .expect("monomorphic checked layouts"),
        threads,
        &FxMap::default(),
    )
}

fn erase_monomorphic(
    checked: &LoweringInput<'_>,
    threads: usize,
    projection_helpers: &FxMap<usize, dictionary::ProjectionOutputs>,
) -> Result<Program> {
    let results = map_items(checked.source.fns.len(), threads, |i| {
        lower::function(checked, &checked.source.fns[i], projection_helpers.get(&i)).map_err(
            |mut e| {
                e.function = Some(checked.source.fns[i].name.clone());
                e
            },
        )
    });
    let mut program = checked.program.clone();
    let base = program.types.len();
    let mut types = checked.types.clone();
    for result in results {
        let (mut function, extra) = result?;
        let mut mapped: Vec<TypeId> = Vec::new();
        for mut ty in extra {
            if let Type::Pointer(t) = &mut ty
                && t.0 >= base
            {
                *t = mapped[t.0 - base];
            }
            let id = *types.entry(ty.clone()).or_insert_with(|| {
                let id = TypeId(program.types.len());
                program.types.push(ty);
                id
            });
            mapped.push(id);
        }
        if function.result.0 >= base {
            function.result = mapped[function.result.0 - base];
        }
        for local in &mut function.locals {
            if local.ty.0 >= base {
                local.ty = mapped[local.ty.0 - base];
            }
        }
        program.functions.push(function);
    }
    Ok(program)
}

fn static_elements(t: &core::Term) -> Option<Vec<core::Term>> {
    match t {
        core::Term::Const(n) if n == "arr" => Some(Vec::new()),
        core::Term::App(f, a) => {
            let mut es = static_elements(f)?;
            es.push((**a).clone());
            Some(es)
        }
        _ => None,
    }
}
