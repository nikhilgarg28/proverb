//! The compiler's own run of erased code: how the code of a macro is
//! evaluated (`macro.fn.code`).
//!
//! The reference is `lean/Proverb/CoreSpec/TreeRun.lean`, and this file
//! follows it rule for rule; `cargo xtask diff-run --core` compares the two
//! with each other and with the compiled programs.
//!
//! A value is a tree ([`Val`]): a scalar, or a struct, an enum or an array
//! of values. Every local of a call in progress is a cell holding one
//! value, and a pointer is the index of a cell and a path into its value
//! ([`Ref`]). There are no bytes and no addresses, so nothing a program
//! does here can depend on a layout, apart from the constants `SizeOf`,
//! `OffsetOf`, `AlignOf` and `SpareOf`. Local storage charges are target independent.
//!
//! Only code erased for its exact types is run
//! (`Specialization::AlwaysSpecialize`). The forms a shared generic body
//! uses to move values of a size it does not know are refused, and so is
//! every form the erasure of chapter 13 does not produce.
//!
//! # The bounds
//!
//! Charge calls, loop turns, reached static storage and every node of
//! copied aggregates. Between calls and loop turns, the function text
//! bounds the number of instructions, locals and scalar reads. Each
//! variable-size copy pays for its tree before it starts. Reserve space
//! for every node in reached statics and live frames.
//! The input must be checked specialized IR. Even so, check lifetimes on
//! every indirect access, since a later call can reuse the same storage.

pub mod expressions;
mod prepare;
mod prim;

use proverb_codegen::native_layout::{self, SelectedLayouts};
use proverb_erase::{
    Arg, Function, Index, IntegerValue, LocalId, Mode, Op, Operand, Overflow, Place, Program, Proj,
    Root, Stmt, StmtId, Type, TypeId, Value,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// One step of a path into a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    /// A field of a struct of `of` fields.
    Field {
        index: u32,
        of: u32,
    },
    Element(u64),
    Payload {
        variant: u32,
        field: u32,
    },
}

/// A place: a cell and a path into its value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ref {
    /// Monotonic cell identity, matching TreeRun even when a slot is reused.
    pub cell: usize,
    slot: usize,
    pub path: Vec<Step>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Val {
    /// Storage nothing was written to.
    Empty,
    /// An integer in the form of its type (see `prim`).
    Int(u128),
    Bool(bool),
    Char(u32),
    Unit,
    /// The address of a function: its index.
    Fn(usize),
    Ref(Arc<Ref>),
    /// A slice: `len` elements from `lo` of the array at a place.
    Slice(Arc<Ref>, u64, u64),
    Struct(Vec<Val>),
    Enum(u32, Vec<Val>),
    Array(Vec<Val>),
    /// Immutable text computed by the macro guest. No runtime pointer
    /// and no right to inspect the syntax of an expression.
    Name(std::sync::Arc<expressions::Name>),
    /// A diagnostic may flow through ordinary Result code. Nothing
    /// is reported unless the entry itself returns an error.
    Diagnostic {
        argument: u32,
        message: std::sync::Arc<expressions::Name>,
    },
    /// An immutable range of expression inputs. Neither the arguments
    /// nor syntax trees are stored in the guest. In particular a pack
    /// cannot be returned or spliced as a single expression handle.
    Pack {
        first: u32,
        len: u32,
        reversed: bool,
    },
    /// A value the compiler made for the run ([`Host`]): code a macro
    /// builds. The host owns its parts. Copy a handle, but charge for the
    /// entire logical value, including any parts shared by two splices.
    Made {
        index: u32,
        scalars: u64,
    },
}

/// The functions the compiler supplies to a run: what a call of a function
/// with no body gives, by its resolved function index and arguments.
/// A missing implementation fails the use. Never dispatch by a source spelling.
pub trait Host {
    /// Additional work to charge before invoking a supplied operation.
    /// A refused call never builds its result.
    fn extra_steps(&self, _function: usize, _args: &[Val]) -> u64 {
        0
    }

    fn call(&mut self, function: usize, args: Vec<Val>) -> Option<Result<Val, String>>;
}

/// No function is supplied: a call of a function with no body is stuck.
pub struct NoHost;

impl Host for NoHost {
    fn call(&mut self, _: usize, _: Vec<Val>) -> Option<Result<Val, String>> {
        None
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bound {
    Steps,
    Bytes,
    Depth,
}

/// Why a run ended without a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    Abort,
    /// An intentional rejection names an input position, never a span
    /// from a particular caller of the shared program.
    Rejected {
        argument: u32,
        message: std::sync::Arc<expressions::Name>,
    },
    /// Undefined behaviour, or a form this run refuses.
    Stuck(String),
    Over(Bound),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    pub steps: u64,
    pub bytes: u64,
    pub depth: u32,
}

impl Default for Budget {
    /// The bounds of `macro.fn.code`.
    fn default() -> Self {
        Budget {
            steps: 10_000_000,
            bytes: 256 << 20,
            depth: 512,
        }
    }
}

type Run<T> = Result<T, Stop>;

fn stuck<T>(why: impl Into<String>) -> Run<T> {
    Err(Stop::Stuck(why.into()))
}

fn refused<T>(form: &str) -> Run<T> {
    stuck(format!(
        "{form}: a form of code shared between types, which this run refuses"
    ))
}

static EMPTY: Val = Val::Empty;

/// Count every node, including the tag of a variant with no payload.
fn nodes(v: &Val) -> u64 {
    match v {
        Val::Struct(vs) | Val::Enum(_, vs) | Val::Array(vs) => {
            vs.iter().map(nodes).fold(1, u64::saturating_add)
        }
        Val::Made { scalars, .. } => *scalars,
        Val::Pack { len, .. } => u64::from(*len),
        Val::Diagnostic { .. } => 2,
        _ => 1,
    }
}

// A target-independent allowance for a Val, cell identity and vector storage.
const NODE_BYTES: u64 = 64;
const MAX_NESTING: usize = 16_384;

/// What an operation needs to know of a scalar's type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Int { bits: u32, signed: bool },
    Bool,
    Char,
    Other,
}

/// Validate aggregate depth before recursive layout, initialization, cloning
/// and drop. Memoize depth as well as size so sharing cannot hide a long path.
fn shape(
    p: &Program,
    t: TypeId,
    known: &mut BTreeMap<usize, (u64, usize)>,
    level: usize,
) -> Run<(u64, usize)> {
    if level > 256 {
        return Err(Stop::Over(Bound::Depth));
    }
    if let Some(&pair) = known.get(&t.0) {
        return Ok(pair);
    }
    let mut depth = 1;
    let mut child = |u| {
        let (n, d) = shape(p, u, known, level + 1)?;
        depth = depth.max(1 + d);
        Ok::<_, Stop>(n)
    };
    let n = match &p.types[t.0] {
        Type::Array(e, n) => child(*e)?.saturating_mul(*n),
        Type::Struct(i) => p.structs[*i]
            .fields
            .iter()
            .try_fold(0u64, |n, f| Ok::<_, Stop>(n.saturating_add(child(f.ty)?)))?,
        Type::Enum(i) => {
            let mut largest = 0;
            for v in &p.enums[*i].variants {
                let mut sum = 0u64;
                for &u in &v.fields {
                    sum = sum.saturating_add(child(u)?);
                }
                largest = largest.max(sum);
            }
            largest
        }
        _ => 0,
    };
    if depth > 256 {
        return Err(Stop::Over(Bound::Depth));
    }
    let result = (n.saturating_add(1), depth);
    known.insert(t.0, result);
    Ok(result)
}

/// What is fixed for a function: the bytes of its locals, and which of
/// them are parameters passed by reference.
struct Shape<'p> {
    function: &'p Function,
    bytes: u64,
    by_reference: Vec<bool>,
}

#[derive(Clone, Copy)]
struct Frame<'p> {
    /// Look up the function once on entry, not at every local access.
    shape: &'p Shape<'p>,
    /// The cell of the function's first local.
    base: usize,
}

impl Frame<'_> {
    fn local_type(self, l: LocalId) -> TypeId {
        self.shape.function.locals[l.0].ty
    }
}

/// What a call is given: the arguments written at a call in the program,
/// with the frame they are read in, or values from the compiler.
enum Given<'p> {
    Args(&'p [Arg], Frame<'p>),
    Values(Vec<Val>),
}

enum Flow {
    Normal,
    Return(Val),
    Break(usize),
    Continue(usize),
}

struct Machine<'p, 'h> {
    p: &'p Program,
    host: &'h mut dyn Host,
    layouts: &'p SelectedLayouts,
    static_ids: &'p [usize],
    shapes: &'p BTreeMap<usize, Shape<'p>>,
    allowed: Option<&'p BTreeSet<usize>>,
    /// The statics, then the locals of each call in progress.
    cells: Vec<Val>,
    identities: Vec<usize>,
    next: usize,
    nesting: usize,
    /// What is left of each bound.
    left: Budget,
    /// The least that was ever left of the bytes and of the depth.
    low: Budget,
}

/// A specialized closure, prepared once and shared by uses on compiler
/// workers. No mutable evaluation state or remaining budgets are shared.
pub struct Prepared<'p> {
    p: &'p Program,
    entry: usize,
    allowed: Option<BTreeSet<usize>>,
    plan: Plan<'p>,
}

/// Metadata for one immutable program. Per-entry authority and mutable
/// machine state are kept separate from layout and initializer work.
struct Plan<'p> {
    layouts: SelectedLayouts,
    static_ids: Vec<usize>,
    shapes: BTreeMap<usize, Shape<'p>>,
    statics: Vec<Val>,
    static_nodes: u64,
}

impl<'p> Prepared<'p> {
    /// The source checker must already have accepted the code and supplied
    /// the exact indices of authorized bodyless functions after erasure.
    pub fn new(p: &'p Program, entry: usize, mut supplied: impl FnMut(usize) -> bool) -> Run<Self> {
        Self::build(p, entry, Some(&mut supplied))
    }

    fn build(
        p: &'p Program,
        entry: usize,
        supplied: Option<&mut dyn FnMut(usize) -> bool>,
    ) -> Run<Self> {
        let checked = supplied.is_some();
        let reach = prepare::admit(p, entry, supplied)?;
        let plan = Plan::new(p, &reach)?;
        Ok(Self {
            p,
            entry,
            allowed: checked.then_some(reach.functions),
            plan,
        })
    }

    /// Run with a fresh host on a worker sized for the nesting limit.
    ///
    /// Whoever turns the result into data must refuse two things in it that
    /// are no error here: `Val::Empty`, storage that the function left
    /// unwritten, where the type has bytes, and a `Val::Ref` or `Val::Slice` whose cell isn't one of the
    /// program's statics, which is the address of a local of an ended call.
    pub fn evaluate(
        &self,
        args: Vec<Val>,
        budget: Budget,
        host: &mut (dyn Host + Send),
    ) -> (Run<Val>, Budget) {
        on_worker(move || self.evaluate_here(args, budget, host))
    }

    fn evaluate_here(
        &self,
        args: Vec<Val>,
        budget: Budget,
        host: &mut dyn Host,
    ) -> (Run<Val>, Budget) {
        let mut m = self
            .plan
            .machine(self.p, self.allowed.as_ref(), budget, host);
        let result = (|| {
            let bytes = self.plan.static_nodes * NODE_BYTES;
            if bytes > m.left.bytes {
                return Err(Stop::Over(Bound::Bytes));
            }
            m.spend(self.plan.static_nodes)?;
            m.left.bytes -= bytes;
            m.low.bytes = m.left.bytes;
            m.cells.clone_from(&self.plan.statics);
            m.identities.extend_from_slice(&self.plan.static_ids);
            m.call(self.entry, args)
        })();
        (result, m.used(budget))
    }
}

impl<'p> Plan<'p> {
    fn new(p: &'p Program, reach: &prepare::Reach) -> Run<Self> {
        let mut known = BTreeMap::new();
        let mut shapes = BTreeMap::new();
        for &i in &reach.functions {
            let f = &p.functions[i];
            if f.body.is_none() {
                continue;
            }
            let mut by_reference = vec![false; f.locals.len()];
            for param in &f.params {
                by_reference[param.local.0] = param.mode != Mode::Value;
            }
            let mut bytes = 0u64;
            for l in &f.locals {
                let (n, _) = shape(p, l.ty, &mut known, 0)?;
                bytes = bytes.saturating_add(n.saturating_mul(NODE_BYTES));
            }
            shapes.insert(
                i,
                Shape {
                    function: f,
                    bytes,
                    by_reference,
                },
            );
        }
        let mut count = 0u64;
        for &i in &reach.statics {
            let (n, _) = shape(p, p.statics[i].ty, &mut known, 0)?;
            count = count.saturating_add(n);
            if count.saturating_mul(NODE_BYTES) > Budget::default().bytes {
                return Err(Stop::Over(Bound::Bytes));
            }
        }
        for &i in &reach.types {
            shape(p, TypeId(i), &mut known, 0)?;
        }
        let layouts = native_layout::selected_layouts(p, reach.types.iter().copied().map(TypeId))
            .map_err(Stop::Stuck)?;
        let mut prepared = Self {
            layouts,
            static_ids: reach.statics.iter().copied().collect(),
            shapes,
            statics: Vec::new(),
            static_nodes: count,
        };
        let mut host = NoHost;
        let mut m = prepared.machine(p, None, Budget::default(), &mut host);
        for &i in &reach.statics {
            let s = &p.statics[i];
            let mut scalars = s.init.iter();
            let mut tags = s.variants.iter();
            let v = m.initial(s.ty, &mut scalars, &mut tags)?;
            if scalars.next().is_some() || tags.next().is_some() {
                return stuck("surplus static initializer values");
            }
            m.cells.push(v);
        }
        prepared.statics = m.cells;
        Ok(prepared)
    }

    fn machine<'a, 'h>(
        &'a self,
        p: &'a Program,
        allowed: Option<&'a BTreeSet<usize>>,
        budget: Budget,
        host: &'h mut dyn Host,
    ) -> Machine<'a, 'h> {
        Machine {
            p,
            host,
            layouts: &self.layouts,
            static_ids: &self.static_ids,
            shapes: &self.shapes,
            allowed,
            cells: Vec::new(),
            identities: Vec::new(),
            next: p.statics.len(),
            nesting: MAX_NESTING,
            left: budget,
            low: budget,
        }
    }
}

impl<'p, 'h> Machine<'p, 'h> {
    /// What the run has used of a budget it was given: its steps, and the
    /// most bytes and the most nested calls it had in progress at once.
    pub fn used(&self, of: Budget) -> Budget {
        Budget {
            steps: of.steps - self.left.steps,
            bytes: of.bytes - self.low.bytes,
            depth: of.depth - self.low.depth,
        }
    }

    /// Call a function with the values of its arguments, each passed by
    /// value.
    pub fn call(&mut self, function: usize, args: Vec<Val>) -> Run<Val> {
        self.call_fn(function, Given::Values(args))
    }

    fn spend(&mut self, n: u64) -> Run<()> {
        match self.left.steps.checked_sub(n) {
            Some(left) => {
                self.left.steps = left;
                Ok(())
            }
            None => Err(Stop::Over(Bound::Steps)),
        }
    }

    fn kind(&self, t: TypeId) -> Kind {
        match self.p.types[t.0] {
            Type::U32 => Kind::Int {
                bits: 32,
                signed: false,
            },
            Type::Integer { bits, signed } => Kind::Int { bits, signed },
            Type::Bool => Kind::Bool,
            Type::Char => Kind::Char,
            _ => Kind::Other,
        }
    }

    /// The value of a static: its initializer's constants, one for each
    /// scalar of its type in order.
    fn initial(
        &self,
        t: TypeId,
        init: &mut std::slice::Iter<'_, Operand>,
        tags: &mut std::slice::Iter<'_, usize>,
    ) -> Run<Val> {
        match &self.p.types[t.0] {
            Type::Struct(s) => self.p.structs[*s]
                .fields
                .iter()
                .map(|f| self.initial(f.ty, init, tags))
                .collect::<Run<_>>()
                .map(Val::Struct),
            Type::Array(u, n) => (0..*n)
                .map(|_| self.initial(*u, init, tags))
                .collect::<Run<_>>()
                .map(Val::Array),
            Type::Enum(e) => {
                let Some(&index) = tags.next() else {
                    return stuck("missing static variant");
                };
                let Some(variant) = self.p.enums[*e].variants.get(index) else {
                    return stuck("no such static variant");
                };
                let fields = variant
                    .fields
                    .iter()
                    .map(|ty| self.initial(*ty, init, tags))
                    .collect::<Run<_>>()?;
                Ok(Val::Enum(index as u32, fields))
            }
            // A handle to a slice is an address and a length.
            Type::Slice(_) => {
                let (Some(at), Some(len)) = (init.next(), init.next()) else {
                    return stuck("missing static initializer value");
                };
                match (self.constant(at)?.0, self.constant(len)?.0) {
                    (Val::Ref(base), Val::Int(n)) => Ok(Val::Slice(base, 0, n as u64)),
                    _ => stuck("a static slice other than an address and a length"),
                }
            }
            _ => match init.next() {
                None => stuck("missing static initializer value"),
                Some(Operand::Read(_)) => stuck("a static initialized by a read"),
                Some(o) => Ok(self.constant(o)?.0),
            },
        }
    }

    /// Reached statics occupy consecutive slots in increasing ID order.
    /// A contiguous range needs only an offset. Gaps cost a binary search,
    /// never storage proportional to the number of unrelated statics.
    fn static_slot(&self, id: usize) -> usize {
        let offset = id - self.static_ids[0];
        if self.static_ids.get(offset) == Some(&id) {
            offset
        } else {
            self.static_ids.binary_search(&id).expect("reached static")
        }
    }

    /// A constant operand's value and kind.
    fn constant(&self, o: &Operand) -> Run<(Val, Kind)> {
        // `usize` is the target's: `u32` on a 32-bit target.
        let usize = Kind::Int {
            bits: self.p.pointer_bits(),
            signed: false,
        };
        Ok(match o {
            Operand::ForeignFn(_) => return stuck("foreign function"),
            Operand::Address(s) => (
                Val::Ref(Arc::new(Ref {
                    cell: *s,
                    slot: self.static_slot(*s),
                    path: vec![],
                })),
                Kind::Other,
            ),
            Operand::Function(g) => (Val::Fn(*g), Kind::Other),
            Operand::U32(n) => (
                Val::Int(u128::from(*n)),
                Kind::Int {
                    bits: 32,
                    signed: false,
                },
            ),
            Operand::Integer {
                bits,
                signed,
                value,
            } => {
                let raw = match value {
                    IntegerValue::Signed(v) => *v as u128,
                    IntegerValue::Unsigned(v) => *v,
                };
                (
                    Val::Int(prim::form(*bits, *signed, raw)),
                    Kind::Int {
                        bits: *bits,
                        signed: *signed,
                    },
                )
            }
            Operand::Bool(b) => (Val::Bool(*b), Kind::Bool),
            Operand::Char(c) => (Val::Char(*c), Kind::Char),
            Operand::Unit => (Val::Unit, Kind::Other),
            Operand::SizeOf(t) => (Val::Int(u128::from(self.layouts[t].size)), usize),
            Operand::OffsetOf(t, field) => {
                let Some(&offset) = self.layouts[t].fields.get(*field) else {
                    return stuck("no such record field");
                };
                (Val::Int(offset.into()), usize)
            }
            Operand::AlignOf(t) => (Val::Int(u128::from(self.layouts[t].align)), usize),
            Operand::SpareOf(t, part) => (
                Val::Int(self.layouts[t].spare(*part).into()),
                Kind::Int {
                    bits: 64,
                    signed: false,
                },
            ),
            Operand::EnumOf(..) => return stuck("a form of code shared between types"),
            Operand::Read(_) => unreachable!("a read is not a constant"),
        })
    }

    // --- places ---

    /// The part of a cell's value at a path.
    fn part(&self, r: &Ref) -> Run<&Val> {
        Self::part_in(&self.cells, &self.identities, r)
    }

    fn part_in<'a>(cells: &'a [Val], identities: &[usize], r: &Ref) -> Run<&'a Val> {
        if identities.get(r.slot) != Some(&r.cell) {
            return stuck("a pointer to a local whose call has ended");
        }
        let Some(mut v) = cells.get(r.slot) else {
            return stuck("a pointer to a local whose call has ended");
        };
        for step in &r.path {
            v = match (step, v) {
                (Step::Field { index, .. }, Val::Struct(vs)) => match vs.get(*index as usize) {
                    Some(u) => u,
                    None => return stuck("no such field"),
                },
                // A field of a struct nothing was written to.
                (Step::Field { .. }, Val::Empty) => &EMPTY,
                (Step::Field { .. }, _) => return stuck("a field of a value that is not a struct"),
                (Step::Element(i), Val::Array(vs)) => match vs.get(*i as usize) {
                    Some(u) => u,
                    None => return stuck("an element past the end"),
                },
                (Step::Element(_), Val::Empty) => {
                    return stuck("an element of an array that was not written");
                }
                (Step::Element(_), _) => {
                    return stuck("an element of a value that is not an array");
                }
                (Step::Payload { variant, field }, Val::Enum(holds, vs)) => {
                    if holds != variant {
                        return stuck("a payload of a variant the value does not hold");
                    }
                    match vs.get(*field as usize) {
                        Some(u) => u,
                        None => return stuck("no such payload field"),
                    }
                }
                (Step::Payload { .. }, _) => {
                    return stuck("a payload of a value that is not an enum");
                }
            };
        }
        Ok(v)
    }

    /// Replace the part of a cell's value at a path.
    fn write(&mut self, r: &Ref, new: Val) -> Run<()> {
        if self.identities.get(r.slot) != Some(&r.cell) {
            return stuck("a pointer to a local whose call has ended");
        }
        let Some(mut v) = self.cells.get_mut(r.slot) else {
            return stuck("a pointer to a local whose call has ended");
        };
        for step in &r.path {
            v = match step {
                Step::Field { index, of } => {
                    // The first write to a field of a struct makes its fields.
                    if matches!(v, Val::Empty) {
                        *v = Val::Struct(vec![Val::Empty; *of as usize]);
                    }
                    let Val::Struct(vs) = v else {
                        return stuck("a field of a value that is not a struct");
                    };
                    match vs.get_mut(*index as usize) {
                        Some(u) => u,
                        None => return stuck("no such field"),
                    }
                }
                Step::Element(i) => match v {
                    Val::Array(vs) => match vs.get_mut(*i as usize) {
                        Some(u) => u,
                        None => return stuck("an element past the end"),
                    },
                    Val::Empty => return stuck("an element of an array that was not written"),
                    _ => return stuck("an element of a value that is not an array"),
                },
                Step::Payload { variant, field } => match v {
                    Val::Enum(holds, vs) => {
                        if holds != variant {
                            return stuck("a payload of a variant the value does not hold");
                        }
                        match vs.get_mut(*field as usize) {
                            Some(u) => u,
                            None => return stuck("no such payload field"),
                        }
                    }
                    _ => return stuck("a payload of a value that is not an enum"),
                },
            };
        }
        *v = new;
        Ok(())
    }

    /// Where a local is: its own cell, or for a parameter passed by
    /// reference the caller's place.
    fn local(&self, fr: Frame<'p>, l: LocalId) -> Run<Ref> {
        let cell = fr.base + l.0;
        if fr.shape.by_reference[l.0] {
            match &self.cells[cell] {
                Val::Ref(r) => Ok((**r).clone()),
                _ => stuck("a parameter by reference that was not passed"),
            }
        } else {
            Ok(Ref {
                cell: self.identities[cell],
                slot: cell,
                path: Vec::new(),
            })
        }
    }

    /// A count held in an integer of a type.
    fn count(&self, v: &Val, t: TypeId) -> Run<u64> {
        match (v, self.kind(t)) {
            (Val::Int(n), Kind::Int { signed, .. }) => {
                if signed && (*n as i128) < 0 {
                    return stuck("a negative count");
                }
                u64::try_from(*n).or_else(|_| stuck("a count past any sequence"))
            }
            _ => stuck("a count that is not an integer"),
        }
    }

    fn index(&self, fr: Frame<'p>, ix: &Index) -> Run<u64> {
        match ix {
            Index::Literal(n) => Ok(*n),
            Index::Local(l) => self.count(self.part(&self.local(fr, *l)?)?, fr.local_type(*l)),
            Index::Deref(l) => {
                let Type::Pointer(t) = self.p.types[fr.local_type(*l).0] else {
                    return stuck("an index through a value that is not a pointer");
                };
                match self.part(&self.local(fr, *l)?)? {
                    Val::Ref(r) => self.count(self.part(r)?, t),
                    _ => stuck("an index through a value that is not a pointer"),
                }
            }
        }
    }

    /// The array an array or slice place names, the first of its elements
    /// the place reaches, how many it reaches, and their type.
    fn sequence(&self, r: Ref, t: TypeId) -> Run<(Ref, u64, u64, TypeId)> {
        match self.p.types[t.0] {
            Type::Array(u, n) => Ok((r, 0, n, u)),
            Type::Slice(u) => match self.part(&r)? {
                Val::Slice(base, lo, n) => Ok(((**base).clone(), *lo, *n, u)),
                _ => stuck("a slice that was not written"),
            },
            _ => stuck("an element of a value that is neither an array nor a slice"),
        }
    }

    /// Where a place is, and its type.
    fn place(&self, fr: Frame<'p>, p: &Place) -> Run<(Ref, TypeId)> {
        let (mut r, mut t) = match p.root {
            Root::Local(l) => (self.local(fr, l)?, fr.local_type(l)),
            Root::Static(s) => (
                Ref {
                    cell: s,
                    slot: self.static_slot(s),
                    path: Vec::new(),
                },
                self.p.statics[s].ty,
            ),
        };
        for proj in &p.path {
            if r.path.len() >= 256 {
                return Err(Stop::Over(Bound::Depth));
            }
            match (proj, &self.p.types[t.0]) {
                (Proj::Deref, Type::Pointer(u)) => {
                    let Val::Ref(to) = self.part(&r)? else {
                        return stuck("the pointee of a value that is not a pointer");
                    };
                    r = (**to).clone();
                    t = *u;
                }
                (Proj::Field(i), Type::Struct(s)) => {
                    let fields = &self.p.structs[*s].fields;
                    let Some(f) = fields.get(*i) else {
                        return stuck("no such field");
                    };
                    r.path.push(Step::Field {
                        index: *i as u32,
                        of: fields.len() as u32,
                    });
                    t = f.ty;
                }
                (Proj::Element(ix), _) => {
                    let (base, lo, n, u) = self.sequence(r, t)?;
                    let i = self.index(fr, ix)?;
                    if i >= n {
                        return stuck("an element past the end");
                    }
                    r = base;
                    r.path.push(Step::Element(lo + i));
                    t = u;
                }
                (Proj::Payload { variant, field }, Type::Enum(e)) => {
                    let Some(v) = self.p.enums[*e].variants.get(*variant) else {
                        return stuck("no such variant");
                    };
                    let Some(u) = v.fields.get(*field) else {
                        return stuck("no such payload field");
                    };
                    r.path.push(Step::Payload {
                        variant: *variant as u32,
                        field: *field as u32,
                    });
                    t = *u;
                }
                _ => return stuck("a projection the place's type does not have"),
            }
        }
        Ok((r, t))
    }

    // --- values ---

    /// Charge the full tree before cloning any part of it.
    fn operand(&mut self, fr: Frame<'p>, o: &Operand) -> Run<(Val, Kind)> {
        let Operand::Read(p) = o else {
            return self.constant(o);
        };
        // A read of a local that is not a parameter by reference, the
        // common case, makes no path.
        let (v, t) = match (p.root, p.path.is_empty()) {
            (Root::Local(l), true) if !fr.shape.by_reference[l.0] => {
                (&self.cells[fr.base + l.0], fr.local_type(l))
            }
            _ => {
                let (r, t) = self.place(fr, p)?;
                (Self::part_in(&self.cells, &self.identities, &r)?, t)
            }
        };
        if matches!(
            v,
            Val::Array(_)
                | Val::Struct(_)
                | Val::Enum(..)
                | Val::Made { .. }
                | Val::Pack { .. }
                | Val::Diagnostic { .. }
        ) {
            self.left.steps = self
                .left
                .steps
                .checked_sub(nodes(v))
                .ok_or(Stop::Over(Bound::Steps))?;
        }
        Ok((v.clone(), self.kind(t)))
    }

    fn of_prim(out: prim::Out) -> Run<Val> {
        match out {
            prim::Out::Int(v) => Ok(Val::Int(v)),
            prim::Out::Bool(b) => Ok(Val::Bool(b)),
            prim::Out::Abort => Err(Stop::Abort),
            prim::Out::Undefined(why) => stuck(why),
        }
    }

    fn value(&mut self, fr: Frame<'p>, dest: TypeId, v: &'p Value) -> Run<Val> {
        match v {
            Value::StartThread(..) | Value::JoinThread(_) => refused("thread"),
            Value::Use(o) | Value::FloatBitConversion(o) => Ok(self.operand(fr, o)?.0),
            Value::Prim(op, mode, a, b) => {
                let (a, ka) = self.operand(fr, a)?;
                let (b, kb) = self.operand(fr, b)?;
                // An operation's width is its operands'; a flag's result
                // is a `bool`.
                let width = if *mode == Overflow::Flag {
                    ka
                } else {
                    self.kind(dest)
                };
                if op.is_comparison() {
                    return match (a, b) {
                        (Val::Int(x), Val::Int(y)) => {
                            let signed = matches!(ka, Kind::Int { signed: true, .. });
                            Ok(Val::Bool(prim::compare(*op, signed, x, y)))
                        }
                        (Val::Char(x), Val::Char(y)) => {
                            Ok(Val::Bool(prim::compare(*op, false, x.into(), y.into())))
                        }
                        (Val::Bool(x), Val::Bool(y)) => {
                            Ok(Val::Bool(prim::compare(*op, false, x.into(), y.into())))
                        }
                        _ => stuck("a comparison of operands of another type"),
                    };
                }
                match (width, a, b) {
                    (Kind::Int { bits, signed }, Val::Int(x), Val::Int(y)) => {
                        Self::of_prim(prim::arith(
                            *op,
                            *mode,
                            bits,
                            signed,
                            x,
                            y,
                            matches!(kb, Kind::Int { signed: true, .. }),
                        ))
                    }
                    (_, Val::Bool(x), Val::Bool(y)) => match op {
                        Op::BitAnd => Ok(Val::Bool(x && y)),
                        Op::BitOr => Ok(Val::Bool(x || y)),
                        Op::BitXor => Ok(Val::Bool(x != y)),
                        _ => stuck("arithmetic on booleans"),
                    },
                    _ => stuck("arithmetic on operands of another type"),
                }
            }
            Value::Count(op, o) => match self.operand(fr, o)? {
                (Val::Int(x), Kind::Int { bits, .. }) => {
                    Ok(Val::Int(prim::count(*op, bits, x).into()))
                }
                _ => stuck("a bit count of an operand of another type"),
            },
            Value::Not(o) => match (self.kind(dest), self.operand(fr, o)?.0) {
                (Kind::Int { bits, signed }, Val::Int(x)) => {
                    Ok(Val::Int(prim::not(bits, signed, x)))
                }
                (_, Val::Bool(x)) => Ok(Val::Bool(!x)),
                _ => stuck("a complement of an operand of another type"),
            },
            Value::Neg(mode, o) => {
                let (v, k) = self.operand(fr, o)?;
                let width = if *mode == Overflow::Flag {
                    k
                } else {
                    self.kind(dest)
                };
                match (width, v) {
                    (Kind::Int { bits, signed }, Val::Int(x)) => {
                        Self::of_prim(prim::neg(*mode, bits, signed, x))
                    }
                    _ => stuck("a negation of an operand of another type"),
                }
            }
            Value::Convert(mode, o, t) => match (self.kind(*t), self.operand(fr, o)?) {
                (Kind::Int { bits, signed }, (Val::Int(x), Kind::Int { signed: from, .. })) => {
                    Self::of_prim(prim::convert(*mode, from, x, bits, signed))
                }
                _ => stuck("a conversion of an operand of another type"),
            },
            Value::Call(g, args) => self.call_fn(*g, Given::Args(args, fr)),
            Value::CallPtr(o, args) => match self.operand(fr, o)?.0 {
                Val::Fn(g) => self.call_fn(g, Given::Args(args, fr)),
                _ => stuck("a call through a value that is not a function address"),
            },
            Value::Struct(_, os) => Ok(Val::Struct(self.operands(fr, os)?)),
            Value::Enum(_, variant, os) => Ok(Val::Enum(*variant as u32, self.operands(fr, os)?)),
            Value::Address(p) => Ok(Val::Ref(Arc::new(self.place(fr, p)?.0))),
            Value::Array(os) => Ok(Val::Array(self.operands(fr, os)?)),
            Value::ArrayRepeat(o) => {
                let Type::Array(_, n) = self.p.types[dest.0] else {
                    return stuck("a repeated array assigned to a non-array");
                };
                let v = self.operand(fr, o)?.0;
                self.spend(n.saturating_mul(nodes(&v)))?;
                Ok(Val::Array(vec![v; n as usize]))
            }
            Value::Range(p, lo, hi) => {
                let (r, t) = self.place(fr, p)?;
                let (base, first, n, _) = self.sequence(r, t)?;
                let lo = self.index(fr, lo)?;
                let hi = self.index(fr, hi)?;
                if lo > hi || hi > n {
                    return stuck("a range outside its sequence");
                }
                Ok(Val::Slice(Arc::new(base), first + lo, hi - lo))
            }
            Value::SliceData(p) => {
                let (r, t) = self.place(fr, p)?;
                let (mut base, first, _, elem) = self.sequence(r, t)?;
                if self.p.types[dest.0] != Type::Pointer(elem) {
                    return stuck("pointerCast");
                }
                // An empty slice still has a data pointer, possibly one past
                // the array. Form the path without reading the element.
                if base.path.len() >= 256 {
                    return Err(Stop::Over(Bound::Depth));
                }
                base.path.push(Step::Element(first));
                Ok(Val::Ref(Arc::new(base)))
            }
            Value::PointerAddress(_) => stuck("pointerAddress"),
            Value::PointerTag(..) => stuck("pointerTag"),
            Value::PointerClear(..) => stuck("pointerClear"),
            Value::Len(p, _) => {
                let (r, t) = self.place(fr, p)?;
                Ok(Val::Int(self.sequence(r, t)?.2.into()))
            }
            Value::Slot(..) => refused("slot"),
            Value::SlotMark => refused("slotMark"),
            Value::Offset(..) => refused("offset"),
            Value::PointerCast(o, t) if prepare::same_pointer(self.p, fr.shape.function, o, *t) => {
                Ok(self.operand(fr, o)?.0)
            }
            Value::PointerCast(..) => stuck("pointerCast"),
            Value::Load(_) => stuck("load: a form the erasure of chapter 13 does not produce"),
            Value::CharConversion(o) => match (&self.p.types[dest.0], self.operand(fr, o)?.0) {
                (Type::Char, Val::Int(n)) => Ok(Val::Char(n as u32)),
                (Type::U32, Val::Char(c)) => Ok(Val::Int(c.into())),
                _ => stuck("a character conversion of another type"),
            },
            Value::EmptyPtr => stuck("emptyPtr"),
            Value::TryAlloc(..) => stuck("tryAlloc"),
            Value::IsNull(_) => stuck("isNull"),
            Value::NullPtr => stuck("nullPtr"),
        }
    }

    fn operands(&mut self, fr: Frame<'p>, os: &[Operand]) -> Run<Vec<Val>> {
        os.iter().map(|o| Ok(self.operand(fr, o)?.0)).collect()
    }

    // --- calls and statements ---

    fn call_fn(&mut self, g: usize, given: Given<'p>) -> Run<Val> {
        self.spend(1)?;
        let p = self.p;
        let Some(f) = p.functions.get(g) else {
            return stuck("no such function");
        };
        if self.allowed.is_some_and(|seen| !seen.contains(&g)) {
            return stuck("call outside the admitted code");
        }
        let count = match &given {
            Given::Args(args, _) => args.len(),
            Given::Values(values) => values.len(),
        };
        if f.params.len() != count {
            return stuck("a call with the wrong number of arguments");
        }
        let Some(body) = f.body else {
            // A function with no body is the compiler's, if it supplies
            // one at this index: its arguments are values, and one it
            // reads through a shared reference is given as the value it
            // reaches (`ConstArray::len(&self)`), which it cannot change.
            let values = match given {
                Given::Values(values) => values,
                Given::Args(args, caller) => {
                    let mut values = Vec::with_capacity(args.len());
                    for arg in args {
                        values.push(match arg {
                            Arg::Value(o) => self.operand(caller, o)?.0,
                            Arg::Moved(p) => {
                                self.operand(caller, &Operand::Read(p.clone()))?.0
                            }
                            Arg::Shared(place) => {
                                self.operand(caller, &Operand::Read(place.clone()))?.0
                            }
                            Arg::Mutable(_) => {
                                return stuck(format!(
                                    "a call of {}, which has no body, with an argument by mutable reference",
                                    f.name
                                ));
                            }
                        });
                    }
                    values
                }
            };
            self.spend(self.host.extra_steps(g, &values))?;
            return match self.host.call(g, values) {
                Some(Ok(v)) => Ok(v),
                Some(Err(why)) => stuck(why),
                None => stuck(format!("a call of {}, which has no body", f.name)),
            };
        };
        let shape = &self.shapes[&g];
        let bytes = shape.bytes;
        if self.left.depth == 0 {
            return Err(Stop::Over(Bound::Depth));
        }
        if self.left.bytes < bytes {
            return Err(Stop::Over(Bound::Bytes));
        }
        self.left.depth -= 1;
        self.left.bytes -= bytes;
        self.low.depth = self.low.depth.min(self.left.depth);
        self.low.bytes = self.low.bytes.min(self.left.bytes);
        let fr = Frame {
            shape,
            base: self.cells.len(),
        };
        self.identities
            .extend(self.next..self.next + f.locals.len());
        self.next += f.locals.len();
        self.cells
            .extend(f.locals.iter().map(|l| match p.types[l.ty.0] {
                Type::Unit => Val::Unit,
                _ => Val::Empty,
            }));
        match given {
            Given::Args(args, caller) => {
                for (param, arg) in f.params.iter().zip(args) {
                    self.cells[fr.base + param.local.0] = match arg {
                        Arg::Value(o) => self.operand(caller, o)?.0,
                        Arg::Moved(p) => self.operand(caller, &Operand::Read(p.clone()))?.0,
                        Arg::Shared(place) | Arg::Mutable(place) => {
                            Val::Ref(Arc::new(self.place(caller, place)?.0))
                        }
                    };
                }
            }
            Given::Values(values) => {
                for (param, v) in f.params.iter().zip(values) {
                    if param.mode != Mode::Value {
                        return stuck("a call from the compiler with an argument by reference");
                    }
                    self.cells[fr.base + param.local.0] = v;
                }
            }
        }
        let flow = self.exec(fr, body)?;
        self.cells.truncate(fr.base);
        self.identities.truncate(fr.base);
        self.left.depth += 1;
        self.left.bytes += bytes;
        match flow {
            Flow::Return(v) => Ok(v),
            _ => stuck(format!("{} ended without returning", f.name)),
        }
    }

    fn exec(&mut self, fr: Frame<'p>, id: StmtId) -> Run<Flow> {
        if self.nesting == 0 {
            return Err(Stop::Over(Bound::Depth));
        }
        self.nesting -= 1;
        let flow = self.exec_stmt(fr, id);
        self.nesting += 1;
        flow
    }

    fn exec_stmt(&mut self, fr: Frame<'p>, id: StmtId) -> Run<Flow> {
        match &fr.shape.function.statements[id.0] {
            Stmt::Block(ids) => {
                for id in ids {
                    match self.exec(fr, *id)? {
                        Flow::Normal => {}
                        flow => return Ok(flow),
                    }
                }
                Ok(Flow::Normal)
            }
            Stmt::Assign(place, v) => {
                // A whole local that is not a parameter by reference, the
                // common case, makes no path.
                if let Some(l) = place.as_local()
                    && !fr.shape.by_reference[l.0]
                {
                    let v = self.value(fr, fr.local_type(l), v)?;
                    self.cells[fr.base + l.0] = v;
                    return Ok(Flow::Normal);
                }
                let (r, t) = self.place(fr, place)?;
                let v = self.value(fr, t, v)?;
                self.write(&r, v)?;
                Ok(Flow::Normal)
            }
            Stmt::If(o, a, b) => match self.operand(fr, o)?.0 {
                Val::Bool(true) => self.exec(fr, *a),
                Val::Bool(false) => self.exec(fr, *b),
                _ => stuck("a branch on a value that is not a boolean"),
            },
            Stmt::Case(o, arms) => {
                let Val::Enum(v, fields) = self.operand(fr, o)?.0 else {
                    return stuck("a case on a value with no tag");
                };
                let Some(arm) = arms.iter().find(|a| a.variant == v as usize) else {
                    return stuck("no arm for the variant");
                };
                for (x, u) in arm.binds.iter().zip(fields) {
                    let r = self.local(fr, *x)?;
                    self.write(&r, u)?;
                }
                self.exec(fr, arm.body)
            }
            Stmt::CasePlace(place, arms) => {
                // Only the tag is read: nothing is copied.
                let r = self.place(fr, place)?.0;
                let Val::Enum(v, _) = self.part(&r)? else {
                    return stuck("a case on a value with no tag");
                };
                let Some(arm) = arms.iter().find(|a| a.variant == *v as usize) else {
                    return stuck("no arm for the variant");
                };
                self.exec(fr, arm.body)
            }
            Stmt::Loop(l, body) => loop {
                self.spend(1)?;
                match self.exec(fr, *body)? {
                    Flow::Normal => {}
                    Flow::Continue(k) if k == *l => {}
                    Flow::Break(k) if k == *l => return Ok(Flow::Normal),
                    flow => return Ok(flow),
                }
            },
            Stmt::Break(l) => Ok(Flow::Break(*l)),
            Stmt::Continue(l) => Ok(Flow::Continue(*l)),
            Stmt::Return(o) => Ok(Flow::Return(self.operand(fr, o)?.0)),
            Stmt::Abort => Err(Stop::Abort),
            Stmt::Atomic { .. }
            | Stmt::CompareExchange { .. }
            | Stmt::Fence(_)
            | Stmt::Wait(..)
            | Stmt::Wake { .. } => stuck("atomic"),
            Stmt::Start(_) | Stmt::End(_) => Ok(Flow::Normal),
            Stmt::CopyBytes(..) => stuck("copyBytes"),
            Stmt::MoveBytes(..) => stuck("moveBytes"),
            Stmt::SetBytes(..) => stuck("setBytes"),
            Stmt::Free(_) => stuck("free"),
            Stmt::SlotRelease(_) => refused("slotRelease"),
            Stmt::CaseMove(..) => {
                stuck("caseMove: a form the erasure of chapter 13 does not produce")
            }
            Stmt::CaseShared(..) => {
                stuck("caseShared: a form the erasure of chapter 13 does not produce")
            }
            Stmt::Store(..) => stuck("store: a form the erasure of chapter 13 does not produce"),
            Stmt::Assert(_) => stuck("assert: a form the erasure of chapter 13 does not produce"),
            Stmt::Unreachable => stuck("unreachable"),
        }
    }
}

/// Live statements are bounded across all calls, including recursive ones.
/// On unoptimized Linux aarch64, 512 calls with 30 nested statements
/// used 83 MB and the first over-limit frame reached 86 MB. Allow room
/// for larger frames on other hosts and for bounded value traversal.
const STACK_BYTES: usize = 1 << 30;

/// Run a function that takes no arguments on a thread of its own: its
/// result, and what the run used.
pub fn run(p: &Program, function: usize, budget: Budget) -> (Run<Val>, Budget) {
    run_with(p, function, Vec::new(), budget, &mut NoHost)
}

/// Run a function on a thread of its own with the values of its arguments
/// and the functions the compiler supplies: its result, and what the run
/// used.
pub fn run_with(
    p: &Program,
    function: usize,
    args: Vec<Val>,
    budget: Budget,
    host: &mut (dyn Host + Send),
) -> (Run<Val>, Budget) {
    let nothing = Budget {
        steps: 0,
        bytes: 0,
        depth: 0,
    };
    let on_thread = move || {
        // Runtime differential testing deliberately exercises the executed
        // path of ordinary programs, including raw memory refusals.
        let prepared = match Prepared::build(p, function, None) {
            Ok(m) => m,
            Err(stop) => return (Err(stop), nothing),
        };
        prepared.evaluate_here(args, budget, host)
    };
    on_worker(on_thread)
}

fn on_worker(on_thread: impl FnOnce() -> (Run<Val>, Budget) + Send) -> (Run<Val>, Budget) {
    let nothing = Budget {
        steps: 0,
        bytes: 0,
        depth: 0,
    };
    std::thread::scope(|s| {
        match std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn_scoped(s, on_thread)
        {
            Ok(thread) => thread
                .join()
                .unwrap_or_else(|_| (stuck("the run panicked"), nothing)),
            Err(e) => (stuck(format!("no thread for the run: {e}")), nothing),
        }
    })
}

/// The bounds `TreeRun.tight` of the reference: one tight bound each.
pub fn tight() -> [Budget; 3] {
    let b = Budget::default();
    [
        Budget { steps: 12, ..b },
        Budget { bytes: 24, ..b },
        Budget { depth: 2, ..b },
    ]
}

/// How the run of `main` ends, as the compiled program's test harness
/// prints it.
pub fn run_main(p: &Program, budget: Budget) -> String {
    run_main_counted(p, budget).0
}

/// How the run of `main` ends, and what it used.
pub fn run_main_counted(p: &Program, budget: Budget) -> (String, Budget) {
    let Some(main) = p.functions.iter().position(|f| f.name == "main") else {
        let nothing = Budget {
            steps: 0,
            bytes: 0,
            depth: 0,
        };
        return ("stuck: no function main".into(), nothing);
    };
    let (result, used) = run(p, main, budget);
    (render(p, main, &result), used)
}

/// Render a completed attempt without running it again.
pub fn render(p: &Program, main: usize, result: &Result<Val, Stop>) -> String {
    match result {
        Ok(v) => {
            let mut out = Vec::new();
            leaves(p, p.functions[main].result, v, &mut out);
            match out[..] {
                [(Val::Int(n), Type::Integer { bits, signed: true })] => {
                    format!("returns {}", prim::form(*bits, true, *n) as i128)
                }
                [(Val::Int(n), _)] => format!("returns {n}"),
                [(Val::Bool(b), _)] => format!("returns {b}"),
                [] => "returns ()".into(),
                _ => "stuck: a result the harness cannot observe".into(),
            }
        }
        Err(Stop::Abort) => "aborts".into(),
        Err(Stop::Rejected { message, .. }) => format!("rejected: {}", message.as_str()),
        Err(Stop::Stuck(why)) => format!("stuck: {why}"),
        Err(Stop::Over(Bound::Steps)) => "over the bound on steps".into(),
        Err(Stop::Over(Bound::Bytes)) => "over the bound on bytes".into(),
        Err(Stop::Over(Bound::Depth)) => "over the bound on nested calls".into(),
    }
}

/// The scalars of a result with their types, in order.
fn leaves<'a>(p: &'a Program, t: TypeId, v: &'a Val, out: &mut Vec<(&'a Val, &'a Type)>) {
    match (v, &p.types[t.0]) {
        (Val::Struct(vs), Type::Struct(s)) => {
            for (v, f) in vs.iter().zip(&p.structs[*s].fields) {
                leaves(p, f.ty, v, out);
            }
        }
        (Val::Unit, _) => {}
        (v, t) => out.push((v, t)),
    }
}
