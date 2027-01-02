pub use proverb_core::chapter13::{AtomicOp, Order};
use serde::{Deserialize, Serialize};
use std::ops::{Index as At, IndexMut as AtMut};
use std::sync::Arc;

/// A mathematical runtime integer, including values above i128::MAX.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Hash)]
#[serde(untagged)]
pub enum IntegerValue {
    Signed(i128),
    Unsigned(u128),
}

impl IntegerValue {
    pub fn parse(text: &str, signed: bool) -> Option<Self> {
        if signed {
            text.parse().ok().map(Self::Signed)
        } else {
            text.parse().ok().map(Self::Unsigned)
        }
    }

    pub fn signed_min(bits: u32) -> i128 {
        i128::MIN >> (128 - bits)
    }

    pub fn unsigned_max(bits: u32) -> u128 {
        u128::MAX >> (128 - bits)
    }

    pub fn fits(self, bits: u32, signed: bool) -> bool {
        match self {
            Self::Signed(n) if signed => {
                (Self::signed_min(bits)..=!Self::signed_min(bits)).contains(&n)
            }
            Self::Unsigned(n) if !signed => n <= Self::unsigned_max(bits),
            _ => false,
        }
    }

    pub fn bits(self) -> u128 {
        match self {
            Self::Signed(n) => n as u128,
            Self::Unsigned(n) => n,
        }
    }
}

impl std::fmt::Display for IntegerValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Signed(n) => n.fmt(f),
            Self::Unsigned(n) => n.fmt(f),
        }
    }
}

/// Source visibility is resolved before core: private/module/package externs
/// become C; only unrestricted pub extern becomes Export.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Hash)]
pub enum Linkage {
    #[default]
    Internal,
    C,
    Export(String),
    /// A call with the C ABI through a pointer: the function has no body, and is
    /// what the address in its first parameter is of, given the others.
    Through,
}
impl Linkage {
    pub fn is_internal(&self) -> bool {
        matches!(self, Self::Internal)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct TypeId(pub usize);

/// The bytes of the slot stack (W5 of issues/witness-table-dictionaries.md).
/// Each thread has its own.
pub const SLOT_STACK_BYTES: u64 = 8 << 20;

/// The alignment of the slot stack's base. A slot aligned to more is placed
/// by its address.
pub const SLOT_ALIGN: u64 = 16;
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Type {
    U32,
    Integer {
        bits: u32,
        signed: bool,
    },
    Bool,
    Char,
    Float(u32),
    Unit,
    Pointer(TypeId),
    Struct(usize),
    Array(TypeId, u64),
    Slice(TypeId),
    FnPtr(Vec<(Mode, TypeId)>, TypeId),
    /// The address of a function that foreign code calls (`fn.pointer.extern`).
    /// It is only passed on, so nothing here depends on its signature.
    ForeignFn,
    Enum(usize),
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Field {
    pub name: String,
    pub ty: TypeId,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Struct {
    pub name: String,
    pub linkage: Linkage,
    pub copy: bool,
    pub discard: bool,
    /// The backend must not qualify a layout by silently losing logical fields.
    pub has_erased_fields: bool,
    /// An object that foreign code makes (`foreign.object.foreign`). Its one
    /// field gives it an address like any other place. Nothing here reads or
    /// writes that byte, and a backend promises nothing about it: foreign
    /// code may change the object while it is borrowed.
    #[serde(default)]
    pub foreign: bool,
    pub fields: Vec<Field>,
    /// The alignment in bytes that the struct is declared with, a power of
    /// two (`layout.repr.align`). It counts where a value has bytes and its
    /// fields would align it to less.
    pub align: Option<u64>,
    /// Its bytes change behind a `&`: the place of a `static mut`
    /// (`static.mut.handle`), which is written through its address, and the
    /// content of a cell (`cell.holds`).
    pub shared_writes: bool,
    /// The fields whose numbers a proof field of the struct bounds
    /// (`layout.spare.read`), by position, with the first and the last
    /// number that a value has there, where 0 follows the largest. None where no
    /// number is left over.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub numbers: Vec<(usize, Option<(u128, u128)>)>,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Variant {
    pub name: String,
    pub fields: Vec<TypeId>,
    /// One of its fields has a type without values, which may have nothing at
    /// run time and then isn't in `fields`. If none of them has bytes, the
    /// variant takes no part in the layout (`layout.enum.absent`).
    #[serde(default)]
    pub never: bool,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Enum {
    pub name: String,
    pub linkage: Linkage,
    pub variants: Vec<Variant>,
    /// A union (`types.union`): no tag is stored, every payload starts at
    /// offset 0.
    pub untagged: bool,
    /// The integer type of a declared tag (`layout.repr.tag`): a value is a
    /// struct of C of the tag and a union of the payloads. How any other enum
    /// says which variant it is follows from its variants
    /// (`proverb_codegen::native_layout`).
    #[serde(default)]
    pub tag: Option<TypeId>,
    /// The stored bit pattern of a declared tag, by variant. Empty when the
    /// compiler chooses the tag.
    #[serde(default)]
    pub tag_values: Vec<u64>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct LocalId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Local {
    pub name: String,
    pub ty: TypeId,
}
/// How a parameter is passed. A borrowed place is exclusive for the whole
/// call, as Core checked (`core.check.call`): no other argument overlaps it,
/// unless both are `Shared` or the parameter isn't [`Param::apart`]. A backend
/// may rely on that in a function, but not in a call through a pointer, whose
/// type doesn't say which places may overlap.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub enum Mode {
    #[default]
    Value,
    Shared,
    Mutable,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Param {
    pub local: LocalId,
    pub mode: Mode,
    /// The values that the function's `needs` allows, where they are fewer
    /// than all of an unsigned integer's. Every caller proved it, so a
    /// backend may rely on it.
    pub limits: Option<Limits>,
    /// Whether no other argument overlaps the borrowed place. Two parts of a
    /// `Merged` may be one place (`core.check.merged`).
    pub apart: bool,
}
/// The numbers from `least` to `most`, both included.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct Limits {
    pub least: u128,
    pub most: u128,
}
impl Limits {
    pub const ALL: Self = Self {
        least: 0,
        most: u128::MAX,
    };

    /// These limits on an integer of at most `max`, where they leave some of
    /// its values but not all.
    pub fn within(self, max: u128) -> Option<Self> {
        let most = self.most.min(max);
        (self.least <= most && (self.least, most) != (0, max)).then_some(Self { most, ..self })
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Function {
    pub name: String,
    pub linkage: Linkage,
    pub params: Vec<Param>,
    pub result: TypeId,
    pub locals: Vec<Local>,
    pub body: Option<StmtId>,
    pub statements: Vec<Stmt>,
}
impl Function {
    /// Whether it makes or frees slots of the slot stack.
    pub fn uses_slot_stack(&self) -> bool {
        (self.statements.iter()).any(|s| {
            matches!(
                s,
                Stmt::Assign(_, Value::Slot(..) | Value::SlotMark) | Stmt::SlotRelease(_)
            )
        })
    }
    /// Whether it starts threads or waits for them.
    pub fn uses_threads(&self) -> bool {
        let threads = |v: &Value| matches!(v, Value::StartThread(..) | Value::JoinThread(_));
        (self.statements.iter()).any(|s| matches!(s, Stmt::Assign(_, v) if threads(v)))
    }
    /// The type of a function address in this program's type table.
    /// Parameter slots need not be consecutive or start at zero.
    pub fn pointer_type(&self) -> Type {
        Type::FnPtr(
            self.params
                .iter()
                .map(|a| (a.mode, self.locals[a.local.0].ty))
                .collect(),
            self.result,
        )
    }
    /// The address that a call through a pointer goes to.
    pub fn through(&self) -> Option<&Param> {
        match self.linkage {
            Linkage::Through => self.params.first(),
            _ => None,
        }
    }
    /// The parameters of the C function that this one is or calls.
    pub fn c_params(&self) -> &[Param] {
        &self.params[usize::from(self.through().is_some())..]
    }
}
/// What C calls a type in the header, where the type here does not say
/// (`foreign.value`, `foreign.borrow`, `foreign.object`). For a slice it is
/// what C calls an element.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CType {
    /// The type here says it.
    #[default]
    Plain,
    /// A `usize` or `isize`, which is `size_t` or `ptrdiff_t`.
    Size,
    /// A pointer to a type of this name.
    Pointer(Box<CType>),
    /// A `str` or a `CStr`, whose bytes C calls `char`.
    Text,
    /// An `extern enum` without payloads, which is its tag and has this name.
    Tag(String),
    /// A type of this name that C never looks inside.
    Object(String),
    /// A struct of a tag and a union (`foreign.result`).
    Result(Box<CResult>),
    /// A pointer to a function, as C writes the type (`foreign.callback.type`).
    Function(String),
}
impl CType {
    /// The objects that it names, itself, behind pointers or in a union.
    pub fn objects(&self) -> Vec<&str> {
        match self {
            CType::Object(name) => vec![name],
            CType::Pointer(of) => of.objects(),
            CType::Result(of) => of.members.iter().flat_map(|(_, m)| m.objects()).collect(),
            CType::Plain | CType::Size | CType::Text | CType::Tag(_) | CType::Function(_) => vec![],
        }
    }
}
/// How the header declares the struct that C gets for an `Option` or a
/// `Result`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CResult {
    pub name: String,
    /// The members of the union, in the order of the variants that have one.
    pub members: Vec<(String, CType)>,
}
/// A parameter of an exported function as its source declares it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExportParam {
    pub name: String,
    pub of: CType,
}
/// The result of an exported function as its source declares it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExportResult {
    /// A borrowed result is a pointer or a slice in the function itself.
    pub mode: Mode,
    pub of: CType,
    /// The struct that holds a borrowed slice or text (`foreign.names`).
    pub view: Option<String>,
}
/// A promise that C makes when it calls a defined `extern fn`
/// (`foreign.caller`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Promise {
    /// The parameter that `says` is about, by position, a receiver first. A
    /// promise about the whole call has none and is a sentence.
    pub of: Option<usize>,
    pub says: String,
}
/// How C declares an exported function.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExportSignature {
    pub params: Vec<ExportParam>,
    pub result: ExportResult,
    /// What a caller promises, which the header says above the function.
    pub promises: Vec<Promise>,
}
/// What the C header takes from the source of a program's exports. Nothing
/// else depends on it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Header {
    /// Exported functions, by their C names.
    pub functions: std::collections::BTreeMap<String, ExportSignature>,
    /// The fields of the structs that C sees, by the names of [`Struct`]s, and
    /// the payloads of the enums, one variant after the other, by the names of
    /// [`Enum`]s.
    pub fields: std::collections::BTreeMap<String, Vec<CType>>,
    /// The targets of published aliases, by their C names.
    pub aliases: std::collections::BTreeMap<String, CType>,
}
/// The functions or statics of a program. Copies of the program share each
/// of them until one copy writes it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rows<T>(Vec<Arc<T>>);

impl<T> Default for Rows<T> {
    fn default() -> Self {
        Self(vec![])
    }
}

impl<T> Rows<T> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, slot: usize) -> Option<&T> {
        self.0.get(slot).map(|row| &**row)
    }

    pub fn iter(&self) -> RowsIter<'_, T> {
        self.0.iter().map(|row| row)
    }

    pub fn push(&mut self, row: impl Into<Arc<T>>) {
        self.0.push(row.into());
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn pop(&mut self) -> Option<Arc<T>> {
        self.0.pop()
    }

    pub fn insert(&mut self, slot: usize, row: impl Into<Arc<T>>) {
        self.0.insert(slot, row.into());
    }

    /// Put a row in this slot and take out the one that was there.
    pub fn replace(&mut self, slot: usize, row: impl Into<Arc<T>>) -> Arc<T> {
        std::mem::replace(&mut self.0[slot], row.into())
    }

    /// Take these slots from `other`, which has as many rows or more.
    pub fn update(&mut self, other: &Self, slots: &[usize]) {
        for &i in slots {
            match self.0.get_mut(i) {
                Some(old) => old.clone_from(&other.0[i]),
                None => self.0.push(other.0[i].clone()),
            }
        }
    }
}

impl<T: Clone> Rows<T> {
    pub fn get_mut(&mut self, slot: usize) -> Option<&mut T> {
        self.0.get_mut(slot).map(Arc::make_mut)
    }

    /// Change every row, on several threads.
    pub fn for_each_mut(&mut self, threads: usize, f: impl Fn(&mut T) + Sync)
    where
        T: Send + Sync,
    {
        proverb_work::for_each_mut(&mut self.0, threads, |row| f(Arc::make_mut(row)));
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.0.iter_mut().map(Arc::make_mut)
    }
}

impl<T> At<usize> for Rows<T> {
    type Output = T;
    fn index(&self, slot: usize) -> &T {
        &self.0[slot]
    }
}

impl<T: Clone> AtMut<usize> for Rows<T> {
    fn index_mut(&mut self, slot: usize) -> &mut T {
        Arc::make_mut(&mut self.0[slot])
    }
}

impl<T, R: Into<Arc<T>>> FromIterator<R> for Rows<T> {
    fn from_iter<I: IntoIterator<Item = R>>(rows: I) -> Self {
        Self(rows.into_iter().map(Into::into).collect())
    }
}

impl<T> From<Vec<T>> for Rows<T> {
    fn from(rows: Vec<T>) -> Self {
        rows.into_iter().collect()
    }
}

type RowsIter<'a, T> = std::iter::Map<std::slice::Iter<'a, Arc<T>>, fn(&Arc<T>) -> &T>;

impl<'a, T> IntoIterator for &'a Rows<T> {
    type Item = &'a T;
    type IntoIter = RowsIter<'a, T>;
    fn into_iter(self) -> RowsIter<'a, T> {
        self.iter()
    }
}

impl<T: Serialize> Serialize for Rows<T> {
    fn serialize<S: serde::Serializer>(&self, out: S) -> Result<S::Ok, S::Error> {
        out.collect_seq(self.iter())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize)]
pub struct Program {
    /// The target the program is for; a program with none is for a 64-bit
    /// one.
    pub target: Option<proverb_target::Target>,
    pub statics: Rows<Static>,
    pub type_exports: Vec<(String, Option<TypeId>)>,
    #[serde(default)]
    pub header: Header,
    pub types: Vec<Type>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub functions: Rows<Function>,
    /// Only generated functions need a key beyond their qualified name.
    /// Localizing a unit remaps these indices along with its imports.
    pub generated_symbols: std::collections::BTreeMap<usize, [u8; 32]>,
    /// Generated storage is identified by its receiver and complete
    /// bound. The printed name alone can omit logical indices.
    pub generated_data: std::collections::BTreeMap<usize, [u8; 32]>,
    /// The C function that an instance of a generic import calls, by the name
    /// of its declaration (`foreign.callback`): C has one for all of them.
    #[serde(default)]
    pub imported_instances: std::collections::BTreeMap<usize, String>,
    /// The functions without a body that are instances of generic Rust
    /// functions (`rust.generic.instances`).
    #[serde(default)]
    pub rust_calls: std::collections::BTreeMap<usize, RustCall>,
    /// The generic Rust types of which the program has values.
    #[serde(default)]
    pub rust_rooms: Vec<RustRoom>,
}

/// The generic Rust code that a program can use, as the bridge to its crates
/// declares it, by the paths of the declarations.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Rust {
    /// What no other program has, for the names of the C functions.
    pub names: String,
    /// The generic imports that are functions of Rust, and how many of their
    /// parameters are values.
    pub functions: std::collections::BTreeMap<String, usize>,
    /// The types that are Rust's, with and without type parameters.
    pub types: std::collections::BTreeSet<String>,
    /// The structs for the bytes of a value of a generic Rust type. What they
    /// declare says nothing about their size.
    pub rooms: std::collections::BTreeSet<String>,
    /// Rust's traits that a program can implement, and the functions by which
    /// Rust calls such an implementation, with the number of their parameters
    /// that are values (`rust.generic.implement`).
    pub traits: std::collections::BTreeMap<String, Vec<(String, usize)>>,
    /// The size and alignment that rustc gives such a struct at its type
    /// arguments, by the name of that instance. An unknown one is taken to
    /// be empty, and a build asks rustc for it (`rust.generic.sizes`).
    pub sizes: std::collections::BTreeMap<String, (u64, u64)>,
}

/// An instance of a generic Rust function. The C function takes the address of
/// the place for the result, that of each argument, and for each of `own` the
/// address of a pointer to the function that drops a value, or null.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct RustCall {
    /// The name of the C function.
    pub symbol: String,
    /// The name of the import.
    pub function: String,
    pub arguments: Vec<RustArgument>,
    /// The types of the program in the arguments, each once.
    pub own: Vec<RustType>,
    /// What these implement of Rust's traits, as far as the bounds ask for it:
    /// the position in `own`, and the trait with its type arguments. After the
    /// addresses for `own`, the function takes those of pointers to each
    /// function of these traits.
    pub implemented: Vec<(usize, String, Vec<RustArgument>)>,
    /// How many addresses the C function takes.
    pub parameters: usize,
}

/// A type argument of generic Rust code.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum RustArgument {
    /// A type that is the same in both languages, by its name.
    Same(String),
    /// A Rust type by the path of its declaration, at its arguments.
    Rust(String, Vec<RustArgument>),
    /// A type of the program, by its position in `own`.
    Own(usize),
}

/// A type of the program that Rust code is used with.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct RustType {
    pub name: String,
    pub ty: TypeId,
    /// A copy of its bytes is a value too.
    pub copy: bool,
    /// It holds a cell (`cell.holds`).
    pub cell: bool,
}

/// The bytes of a value of a generic Rust type at these arguments, with the
/// size and alignment that the program was erased with.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct RustRoom {
    /// The name of the instance in [`Rust::sizes`].
    pub shown: String,
    /// The path of the struct.
    pub name: String,
    pub arguments: Vec<RustArgument>,
    pub own: Vec<RustType>,
    pub size: u64,
    pub align: u64,
}

pub(crate) fn source_symbol(name: &str) -> [u8; 32] {
    blake3::derive_key("proverb instance path v1", name.as_bytes())
}

pub(crate) fn source_data_symbol(name: &str) -> [u8; 32] {
    blake3::derive_key("proverb image data v1", name.as_bytes())
}

impl Program {
    /// Callable identity only. Object validity also depends on the body,
    /// imported signatures, target, layout and code generation options.
    pub fn function_symbol(&self, id: usize) -> [u8; 32] {
        self.generated_symbols
            .get(&id)
            .copied()
            .unwrap_or_else(|| source_symbol(&self.functions[id].name))
    }

    pub fn data_symbol(&self, id: usize) -> [u8; 32] {
        self.generated_data
            .get(&id)
            .copied()
            .unwrap_or_else(|| source_data_symbol(&self.statics[id].name))
    }

    /// Whether the program writes the static `s` while it runs.
    pub fn writes_static(&self, s: &Static) -> bool {
        self.shared_writes(s.ty)
    }

    /// Whether some byte of a `t` changes behind a `&`: a value of it holds
    /// a cell (`cell.holds`) or is a `static mut`. What a pointer leads to
    /// does not count.
    pub fn shared_writes(&self, t: TypeId) -> bool {
        match &self.types[t.0] {
            Type::Struct(i) => {
                let s = &self.structs[*i];
                s.shared_writes || s.fields.iter().any(|f| self.shared_writes(f.ty))
            }
            Type::Enum(i) => {
                let mut held = self.enums[*i].variants.iter().flat_map(|v| &v.fields);
                held.any(|&t| self.shared_writes(t))
            }
            Type::Array(t, _) | Type::Slice(t) => self.shared_writes(*t),
            _ => false,
        }
    }

    /// The width in bits of the target's pointers and of `usize`.
    pub fn pointer_bits(&self) -> u32 {
        self.target.map_or(64, |t| t.pointer_width.bits())
    }
    /// How the target aligns scalars.
    pub fn scalar_align(&self) -> proverb_target::ScalarAlign {
        self.target.map(|t| t.scalar_align).unwrap_or_default()
    }
    /// The IR type of `usize`: `u32` on a 32-bit target, as every `u32` is.
    pub fn usize_type(&self) -> Type {
        match self.pointer_bits() {
            32 => Type::U32,
            bits => Type::Integer {
                bits,
                signed: false,
            },
        }
    }
}
impl Type {
    /// The width of an unsigned integer type.
    pub fn unsigned_bits(&self) -> Option<u32> {
        match *self {
            Type::U32 => Some(32),
            Type::Integer {
                bits,
                signed: false,
            } => Some(bits),
            _ => None,
        }
    }
}
/// A place is a root followed by projections, applied left to right:
/// `x.f[i]` is `Local(x)` then `Field(f)`, then `Element(i)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Place {
    pub root: Root,
    pub path: Vec<Proj>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Root {
    Local(LocalId),
    Static(usize),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Proj {
    /// The pointee of a pointer.
    Deref,
    Field(usize),
    /// An element of an array or slice.
    Element(Index),
    /// A field of one variant's payload. Core proved the enum holds that variant.
    Payload {
        variant: usize,
        field: usize,
    },
    /// The tag of an `extern enum`, as an integer. Only what C sees of a value
    /// goes through it (`Program::c_value`).
    Tag,
}
impl Place {
    pub fn local(l: LocalId) -> Self {
        Place {
            root: Root::Local(l),
            path: Vec::new(),
        }
    }
    pub fn static_(s: usize) -> Self {
        Place {
            root: Root::Static(s),
            path: Vec::new(),
        }
    }
    pub fn then(mut self, p: Proj) -> Self {
        self.path.push(p);
        self
    }
    pub fn deref(self) -> Self {
        self.then(Proj::Deref)
    }
    pub fn field(self, f: usize) -> Self {
        self.then(Proj::Field(f))
    }
    pub fn element(self, i: Index) -> Self {
        self.then(Proj::Element(i))
    }
    /// The local this place is a bare name for, if it has no projections.
    pub fn as_local(&self) -> Option<LocalId> {
        match (self.root, self.path.is_empty()) {
            (Root::Local(l), true) => Some(l),
            _ => None,
        }
    }
    /// The place one projection shorter, and that projection.
    pub fn split_last(&self) -> Option<(Place, Proj)> {
        let (last, rest) = self.path.split_last()?;
        Some((
            Place {
                root: self.root,
                path: rest.to_vec(),
            },
            *last,
        ))
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Operand {
    Function(usize),
    /// The address by which foreign code calls the function, a
    /// [`Type::ForeignFn`]. Its linkage is not internal.
    ForeignFn(usize),
    /// The address of a static: a pointer to its type, or a byte pointer in a
    /// member table. Only the value of another static has it. A function
    /// borrows the static instead.
    Address(usize),
    Read(Place),
    U32(u32),
    Integer {
        bits: u32,
        signed: bool,
        value: IntegerValue,
    },
    Bool(bool),
    Char(u32),
    Unit,
    /// The size in bytes of a concrete type, as a `usize` of the program's
    /// target, by the backends' layout rule (`proverb_codegen::native_layout`).
    SizeOf(TypeId),
    /// The alignment in bytes of a concrete type, as a `usize`.
    AlignOf(TypeId),
    /// The byte offset of a concrete struct field, counting retained fields.
    OffsetOf(TypeId, usize),
    /// What is known of the spare values of a concrete type
    /// (`layout.spare`).
    SpareOf(TypeId, Spare),
    /// A word of what shared code is told of an enum without a declared tag, a
    /// `u64`. They lie as in the table of `chapter13::body::enum_layout`, where
    /// each field of a variant has [`ENUM_PART`] words.
    EnumOf(TypeId, usize),
}

/// The words in front of the variants in that table ([`Operand::EnumOf`]).
pub const ENUM_RESULT: usize = 14;
/// The words in front of the fields of a variant.
pub const ENUM_HEADER: usize = 7;
pub const ENUM_PART: usize = 7;

/// A part of the spare values of a type (`layout.spare`), a `u64`: a number in
/// each value of it is from `First` to `Last`, where 0 follows the largest number.
/// These four are 0 for a type without spare values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Spare {
    /// The offset of the number.
    At,
    /// How many bytes it has.
    Bytes,
    /// The lowest 64 bits of the number. One of 16 bytes is near to 0 as a
    /// signed number, so it is these with the sign.
    First,
    Last,
    /// 1 for a type without values (`layout.enum.absent`), and 0 for others.
    Never,
}

impl Spare {
    pub const ALL: [Self; 5] = [Self::At, Self::Bytes, Self::First, Self::Last, Self::Never];
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Arg {
    Value(Operand),
    /// A by-value argument whose operand was a `move` of a whole place: the
    /// operand is `Read(p)`. A backend may lend the place itself to the
    /// callee; every other by-value argument is a `Value`.
    Moved(Place),
    Shared(Place),
    Mutable(Place),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Lt,
    Ne,
    Le,
    Gt,
    Ge,
}
impl Op {
    pub fn is_comparison(self) -> bool {
        matches!(self, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge)
    }
}
/// How an integer operation meets a result its type cannot hold
/// (`issues/ir-primitive-modes.md`). Comparisons and bitwise operations
/// cannot overflow and carry `Checked`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Overflow {
    /// Abort when the mathematical result does not fit, or does not exist.
    Checked,
    /// Core proved the checked operation would not abort: no test.
    Proved,
    /// The mathematical result modulo `2^width`; division by zero aborts.
    Wrapping,
    /// Not the result but a `bool`: whether the mathematical result does
    /// not fit (the test `Checked` aborts on). Only `+ - * <<`, negation
    /// and conversion take it. An overflowing chapter 13 operation is the
    /// pair of its `Wrapping` and its `Flag` operation.
    Flag,
}
/// A count of the bits of an unsigned integer, as a `u32`
/// (`ops.int.bit-methods`): its one bits, or the zero bits above its highest
/// or below its lowest one bit (the width, for zero).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum CountOp {
    Ones,
    LeadingZeros,
    TrailingZeros,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Value {
    Use(Operand),
    /// A count of the bits of an unsigned integer operand, a `u32`.
    Count(CountOp, Operand),
    Prim(Op, Overflow, Operand, Operand),
    /// Bitwise complement of an integer; logical not of a `bool`.
    Not(Operand),
    Neg(Overflow, Operand),
    /// An integer converted to the integer type given.
    Convert(Overflow, Operand, TypeId),
    CharConversion(Operand),
    FloatBitConversion(Operand),
    Call(usize, Vec<Arg>),
    Struct(usize, Vec<Operand>),
    Enum(usize, usize, Vec<Operand>),
    Address(Place),
    /// The data pointer stored in a slice descriptor, even for an empty range.
    SliceData(Place),
    Load(LocalId),
    /// Internal layout adapter: object pointers only, never function pointers.
    /// Erasure introduces this after the original generic body was checked.
    PointerCast(Operand, TypeId),
    /// Observe the address as a target word. This does not grant access.
    PointerAddress(Operand),
    /// A non-inbounds byte displacement by tag bits known to be clear,
    /// and its inverse. Both preserve the base pointer's provenance.
    PointerTag(Operand, Operand),
    PointerClear(Operand, Operand),
    /// A pointer plus a number of bytes (a `usize`), as a pointer of the
    /// destination's type: how a shared generic body reaches a field whose
    /// offset it computes from witnesses.
    Offset(Operand, Operand),
    /// A slot of the slot stack of a size and an alignment (both `usize`,
    /// the alignment a power of two), as a pointer of the
    /// destination's type: storage for a value whose size a shared generic
    /// body knows only from a witness. Aborts when the stack is full.
    Slot(Operand, Operand),
    /// The slot stack's top, a `usize`, to be given back by
    /// [`Stmt::SlotRelease`].
    SlotMark,
    Array(Vec<Operand>),
    ArrayRepeat(Operand),
    /// The elements between two positions of an array or a slice, or of the
    /// cells from a held pointer on, as a slice.
    Range(Place, Index, Index),
    Len(Place, u32),
    CallPtr(Operand, Vec<Arg>),
    /// Runtime representation of a synthetic zero-byte region. All identity
    /// is logical. No byte may be accessed through this pointer.
    EmptyPtr,
    /// System allocation of a positive byte count at power-of-two alignment
    /// (both usize). Rounding overflow and allocation failure return null.
    TryAlloc(Operand, Operand),
    /// Start a system thread that calls the function, a `fn(P) -> R`, once
    /// with the pointer. `P` and `R` are structs that hold one pointer and
    /// nothing else ([`Program::holds_one_pointer`]). Gives a pointer that
    /// stands for the thread, or null if the system started none.
    StartThread(Operand, Operand),
    /// Wait until this thread has ended. Gives the pointer in its `R`.
    JoinThread(Operand),
    /// Test the raw result before constructing the success variant.
    IsNull(Operand),
    /// The address in a pointer, a `u64` (`core.rval.addr`).
    /// The pointer with an address, a `u64`, where 0 is null. It leads to any
    /// memory whose address was taken, whatever the number was made from: a
    /// backend hides that from its optimizer (`core.asm.ptr.code`).
    AddressPointer(Operand),
    /// The null pointer, which no source `Ptr` is (`types.ptr`): a variant
    /// of an enum stored as a pointer ([`Program::nullable`]).
    NullPtr,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Arm {
    pub variant: usize,
    pub binds: Vec<LocalId>,
    pub body: StmtId,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct StmtId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Stmt {
    Block(Vec<StmtId>),
    Assign(Place, Value),
    If(Operand, StmtId, StmtId),
    /// Branch on the tag of a value. An arm's `binds` name each runtime
    /// field of its payload, or are empty: the arm leaves the value alone
    /// (`core.check.case`, `V => s`).
    Case(Operand, Vec<Arm>),
    /// Load only the tag. The verifier requires empty payload bindings.
    CasePlace(Place, Vec<Arm>),
    CaseMove(Place, Vec<Arm>),
    /// Store addresses of the selected fields in the arm's pointer locals.
    /// Core checks shared and exclusive access before erasure.
    CaseShared(Place, Vec<Arm>),
    Loop(usize, StmtId),
    Break(usize),
    Continue(usize),
    Return(Operand),
    /// Core proved that no run gets here (`core.check.absurd`).
    Unreachable,
    Abort,
    /// Where a local's lifetime starts: only for a local that also has an
    /// [`End`](Stmt::End) in the function. The LLVM backend tells it so that
    /// slots of locals never live together may share one place; other
    /// backends ignore it.
    Start(LocalId),
    End(LocalId),
    Assert(Operand),
    Store(LocalId, Operand),
    /// Copy a number of bytes (a `u64`) from the second pointer to the
    /// first. The ranges do not overlap. At length zero either pointer may
    /// be null. This is how a shared generic body moves a
    /// value whose size it knows only from a witness.
    CopyBytes(Operand, Operand, Operand),
    /// Copy a number of bytes (a `u64`) from the second pointer to the
    /// first; the ranges may overlap (memmove, RFC 0082 `move`). At length
    /// zero either pointer may be null.
    MoveBytes(Operand, Operand, Operand),
    /// Set a number of bytes (a `u64`) from the pointer to the byte (a
    /// `u8`) (memset, RFC 0082 `write_bytes`). At length zero the pointer
    /// may be null.
    SetBytes(Operand, Operand, Operand),
    /// Free every slot made since the mark (a `u64` from
    /// [`Value::SlotMark`]) was taken.
    SlotRelease(Operand),
    Asm(Asm),
    /// Return a whole allocation to System, at its original address.
    Free(Operand),
    /// An atomic step at a place of an integer, a `bool` or a pointer
    /// (`mach.atomic`). `old` receives the value found there; `value` is what
    /// the step stores or combines with it.
    Atomic {
        op: AtomicOp,
        order: Order,
        old: Option<Place>,
        at: Place,
        value: Option<Operand>,
    },
    /// Write `new` if the place holds `expected`. `done` receives whether it
    /// did, and `old` the value found. `failed` is the order when it did not.
    CompareExchange {
        order: Order,
        failed: Order,
        done: Place,
        old: Place,
        at: Place,
        expected: Operand,
        new: Operand,
    },
    /// A fence of an order other than `relaxed`.
    Fence(Order),
    /// Stop the thread until another one wakes it, if the word at the pointer
    /// holds this `u32`. It may also go on without a cause.
    Wait(Operand, Operand),
    /// Wake one of the threads that wait at the pointer, or all of them. The
    /// pointer is not read through.
    Wake {
        at: Operand,
        all: bool,
    },
}
/// An asm block (`asm.exact`): these lines of the architecture's assembler,
/// each one instruction, and nothing else. It may change the flags whatever
/// its lines are.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Asm {
    pub arch: String,
    pub lines: Vec<String>,
    pub registers: Vec<AsmRegister>,
    pub memory: Vec<AsmMemory>,
}
/// An operand in memory of an asm block. A line has `{n}` for the operand `n`
/// ([`Asm::text`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum AsmMemory {
    /// A place that the lines read, and may write (`core.asm.mem`). With
    /// `home`, an instruction asks for its address (`core.asm.form.home`), so
    /// a backend gives the lines the place itself, and no copy.
    Place {
        place: Place,
        written: bool,
        home: bool,
    },
    /// The memory at an address as the assembler writes it, for a value of
    /// the type (`core.asm.mem.at`). A block with one may read and write any
    /// memory whose address the program has taken.
    Address { text: String, ty: TypeId },
}
impl Asm {
    /// A line with each place in memory as `operand` writes it, and what is
    /// between them as `text` does.
    pub fn text(
        line: &str,
        text: impl Fn(&str) -> String,
        operand: impl Fn(usize) -> String,
    ) -> String {
        let mut parts = line.split('{');
        let mut out = text(parts.next().unwrap_or_default());
        for part in parts {
            let (n, after) = part.split_once('}').expect("a place's number");
            out.push_str(&operand(n.parse().expect("a place's number")));
            out.push_str(&text(after));
        }
        out
    }
}
/// A register of an asm block: the place whose value is loaded into it
/// before the first line, the place where it is stored after the last, and
/// whether the block changes it. One that is stored is changed.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct AsmRegister {
    pub name: String,
    pub input: Option<Place>,
    pub output: Option<Place>,
    pub changed: bool,
}

/// An index interpreted in the surrounding program or instance. Statement
/// and local IDs, projections and variant ordinals are function-local.
pub enum GlobalRef<I, T> {
    Function(I),
    /// A function by the address that foreign code calls.
    ForeignFn(I),
    Static(I),
    Struct(I),
    Enum(I),
    Type(T),
}

// Reachability and relocation must agree about where an index can occur.
// Use the same exhaustive walk for shared and exclusive borrows, with no
// allocation, no cloning of instructions and no mutable access for readers.
macro_rules! globals {
    ($name:ident, $($m:tt)?) => {
        pub fn $name<E>(
            &$($m)? self,
            mut visit: impl FnMut(GlobalRef<&$($m)? usize, &$($m)? TypeId>) -> Result<(), E>,
        ) -> Result<(), E> {
            fn place<E>(
                p: &$($m)? Place,
                visit: &mut impl FnMut(GlobalRef<&$($m)? usize, &$($m)? TypeId>) -> Result<(), E>,
            ) -> Result<(), E> {
                if let Root::Static(id) = &$($m)? p.root {
                    visit(GlobalRef::Static(id))?;
                }
                Ok(())
            }
            fn operand<E>(
                o: &$($m)? Operand,
                visit: &mut impl FnMut(GlobalRef<&$($m)? usize, &$($m)? TypeId>) -> Result<(), E>,
            ) -> Result<(), E> {
                match o {
                    Operand::Function(id) => visit(GlobalRef::Function(id)),
                    Operand::ForeignFn(id) => visit(GlobalRef::ForeignFn(id)),
                    Operand::Address(id) => visit(GlobalRef::Static(id)),
                    Operand::Read(p) => place(p, visit),
                    Operand::SizeOf(t) | Operand::AlignOf(t) | Operand::OffsetOf(t, _) | Operand::SpareOf(t, _) | Operand::EnumOf(t, _) => {
                        visit(GlobalRef::Type(t))
                    }
                    Operand::U32(_) | Operand::Integer { .. } | Operand::Bool(_)
                    | Operand::Char(_) | Operand::Unit => Ok(()),
                }
            }
            fn arguments<E>(
                args: &$($m)? [Arg],
                visit: &mut impl FnMut(GlobalRef<&$($m)? usize, &$($m)? TypeId>) -> Result<(), E>,
            ) -> Result<(), E> {
                for arg in args {
                    match arg {
                        Arg::Value(o) => operand(o, visit)?,
                        Arg::Moved(p) | Arg::Shared(p) | Arg::Mutable(p) => place(p, visit)?,
                    }
                }
                Ok(())
            }
            match self {
                Stmt::Assign(dest, v) => {
                    place(dest, &mut visit)?;
                    match v {
                        Value::Use(o) | Value::CharConversion(o) | Value::FloatBitConversion(o)
                        | Value::Not(o) | Value::Count(_, o) | Value::Neg(_, o)
                        | Value::IsNull(o) | Value::PointerAddress(o) | Value::AddressPointer(o) | Value::JoinThread(o) | Value::ArrayRepeat(o) => operand(o, &mut visit)?,
                        Value::Convert(_, o, t) | Value::PointerCast(o, t) => {
                            operand(o, &mut visit)?;
                            visit(GlobalRef::Type(t))?;
                        }
                        Value::Prim(_, _, a, b) | Value::PointerTag(a, b) | Value::PointerClear(a, b) | Value::Offset(a, b) | Value::Slot(a, b) | Value::TryAlloc(a, b)
                        | Value::StartThread(a, b) => {
                            operand(a, &mut visit)?;
                            operand(b, &mut visit)?;
                        }
                        Value::Call(id, args) => {
                            visit(GlobalRef::Function(id))?;
                            arguments(args, &mut visit)?;
                        }
                        Value::CallPtr(o, args) => {
                            operand(o, &mut visit)?;
                            arguments(args, &mut visit)?;
                        }
                        Value::Struct(id, os) => {
                            visit(GlobalRef::Struct(id))?;
                            for o in os { operand(o, &mut visit)?; }
                        }
                        Value::Enum(id, _, os) => {
                            visit(GlobalRef::Enum(id))?;
                            for o in os { operand(o, &mut visit)?; }
                        }
                        Value::Array(os) => {
                            for o in os { operand(o, &mut visit)?; }
                        }
                        Value::Address(p) | Value::SliceData(p) | Value::Range(p, ..) | Value::Len(p, ..) => {
                            place(p, &mut visit)?;
                        }
                        Value::EmptyPtr | Value::NullPtr | Value::SlotMark | Value::Load(_) => {}
                    }
                }
                Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                    place(p, &mut visit)?;
                }
                Stmt::If(o, ..) | Stmt::Case(o, _) | Stmt::Return(o)
                | Stmt::Assert(o) | Stmt::Free(o) | Stmt::SlotRelease(o) | Stmt::Store(_, o)
                | Stmt::Wake { at: o, .. } => {
                    operand(o, &mut visit)?;
                }
                Stmt::Wait(a, b) => {
                    for o in [a, b] { operand(o, &mut visit)?; }
                }
                Stmt::CopyBytes(a, b, n) | Stmt::MoveBytes(a, b, n) | Stmt::SetBytes(a, b, n) => {
                    for o in [a, b, n] { operand(o, &mut visit)?; }
                }
                Stmt::Asm(asm) => {
                    for r in &$($m)? asm.registers {
                        if let Some(p) = &$($m)? r.input { place(p, &mut visit)?; }
                        if let Some(p) = &$($m)? r.output { place(p, &mut visit)?; }
                    }
                    for m in &$($m)? asm.memory {
                        match m {
                            AsmMemory::Place { place: p, .. } => place(p, &mut visit)?,
                            AsmMemory::Address { ty, .. } => visit(GlobalRef::Type(ty))?,
                        }
                    }
                }
                Stmt::Atomic { old, at, value, .. } => {
                    if let Some(old) = old { place(old, &mut visit)?; }
                    place(at, &mut visit)?;
                    if let Some(value) = value { operand(value, &mut visit)?; }
                }
                Stmt::CompareExchange { done, old, at, expected, new, .. } => {
                    for p in [done, old, at] { place(p, &mut visit)?; }
                    for o in [expected, new] { operand(o, &mut visit)?; }
                }
                Stmt::Block(_) | Stmt::Loop(..) | Stmt::Break(_) | Stmt::Continue(_)
                | Stmt::Unreachable | Stmt::Abort | Stmt::Start(_) | Stmt::End(_) | Stmt::Fence(_) => {}
            }
            Ok(())
        }
    };
}

impl Stmt {
    globals!(try_for_each_global,);
    globals!(try_for_each_global_mut, mut);
}

impl Stmt {
    /// Every operand the statement reads directly (not those of the
    /// statements it contains, nor indices and places).
    pub fn for_each_operand<'a>(&'a self, mut visit: impl FnMut(&'a Operand)) {
        fn args(args: &[Arg]) -> impl Iterator<Item = &Operand> {
            // A `Moved` place is a `Read` of its place, which carries no
            // implicit type of its own.
            args.iter().filter_map(|a| match a {
                Arg::Value(o) => Some(o),
                _ => None,
            })
        }
        match self {
            Stmt::Assign(_, v) => match v {
                Value::Use(o)
                | Value::Count(_, o)
                | Value::Not(o)
                | Value::Neg(_, o)
                | Value::Convert(_, o, _)
                | Value::CharConversion(o)
                | Value::FloatBitConversion(o)
                | Value::PointerAddress(o)
                | Value::PointerCast(o, _)
                | Value::IsNull(o)
                | Value::AddressPointer(o)
                | Value::JoinThread(o)
                | Value::ArrayRepeat(o) => visit(o),
                Value::Prim(_, _, a, b)
                | Value::PointerTag(a, b)
                | Value::PointerClear(a, b)
                | Value::Offset(a, b)
                | Value::Slot(a, b)
                | Value::TryAlloc(a, b)
                | Value::StartThread(a, b) => {
                    visit(a);
                    visit(b);
                }
                Value::Call(_, a) => args(a).for_each(visit),
                Value::CallPtr(o, a) => {
                    visit(o);
                    args(a).for_each(visit);
                }
                Value::Struct(_, os) | Value::Enum(_, _, os) | Value::Array(os) => {
                    os.iter().for_each(visit)
                }
                Value::Address(_)
                | Value::SliceData(_)
                | Value::Load(_)
                | Value::Range(..)
                | Value::Len(..)
                | Value::EmptyPtr
                | Value::NullPtr
                | Value::SlotMark => {}
            },
            Stmt::If(o, ..)
            | Stmt::Case(o, _)
            | Stmt::Return(o)
            | Stmt::Assert(o)
            | Stmt::Store(_, o) => visit(o),
            Stmt::CopyBytes(a, b, n) | Stmt::MoveBytes(a, b, n) | Stmt::SetBytes(a, b, n) => {
                visit(a);
                visit(b);
                visit(n);
            }
            Stmt::Free(o) | Stmt::SlotRelease(o) | Stmt::Wake { at: o, .. } => visit(o),
            Stmt::Wait(at, old) => {
                visit(at);
                visit(old);
            }
            Stmt::Atomic { value, .. } => value.iter().for_each(visit),
            Stmt::CompareExchange { expected, new, .. } => {
                visit(expected);
                visit(new);
            }
            Stmt::Block(_)
            | Stmt::CasePlace(..)
            | Stmt::CaseMove(..)
            | Stmt::CaseShared(..)
            | Stmt::Loop(..)
            | Stmt::Break(_)
            | Stmt::Continue(_)
            | Stmt::Unreachable
            | Stmt::Abort
            | Stmt::Asm(_)
            | Stmt::Start(_)
            | Stmt::End(_)
            | Stmt::Fence(_) => {}
        }
    }

    pub fn operands(&self) -> Vec<&Operand> {
        let mut operands = Vec::new();
        self.for_each_operand(|o| operands.push(o));
        operands
    }
}

impl Program {
    /// Whether a place of the type is an object that foreign code makes.
    pub fn is_foreign_object(&self, t: TypeId) -> bool {
        matches!(self.types[t.0], Type::Struct(s) if self.structs[s].foreign)
    }

    /// Whether a function has an atomic step or a fence.
    pub fn uses_atomics(&self) -> bool {
        self.functions.iter().any(|f| {
            f.statements.iter().any(|s| {
                matches!(
                    s,
                    Stmt::Atomic { .. } | Stmt::CompareExchange { .. } | Stmt::Fence(_)
                )
            })
        })
    }

    /// Whether a function waits to be woken, or wakes others.
    pub fn uses_waits(&self) -> bool {
        let waits = |s: &Stmt| matches!(s, Stmt::Wait(..) | Stmt::Wake { .. });
        (self.functions.iter()).any(|f| f.statements.iter().any(waits))
    }

    /// Whether a function starts threads or waits for them.
    pub fn uses_threads(&self) -> bool {
        self.functions.iter().any(Function::uses_threads)
    }

    /// Whether a function makes or frees slots of the slot stack.
    pub fn uses_slot_stack(&self) -> bool {
        self.functions.iter().any(Function::uses_slot_stack)
    }
}

impl Program {
    /// The type of a root in function `f`.
    pub fn root_ty(&self, f: &Function, r: Root) -> TypeId {
        match r {
            Root::Local(l) => f.locals[l.0].ty,
            Root::Static(s) => self.statics[s].ty,
        }
    }
    /// The type reached by one projection from a value of type `ty`, or `None`
    /// when the projection does not apply to that type.
    pub fn project(&self, ty: TypeId, p: Proj) -> Option<TypeId> {
        match (&self.types[ty.0], p) {
            (Type::Pointer(t), Proj::Deref) => Some(*t),
            (Type::Struct(s), Proj::Field(i)) => self.structs[*s].fields.get(i).map(|f| f.ty),
            (Type::Array(t, _) | Type::Slice(t), Proj::Element(_)) => Some(*t),
            (Type::Enum(e), Proj::Payload { variant, field }) => self.enums[*e]
                .variants
                .get(variant)?
                .fields
                .get(field)
                .copied(),
            (Type::Enum(e), Proj::Tag) => self.enums[*e].tag,
            _ => None,
        }
    }
    /// The type of a well-formed place; the verifier checks well-formedness.
    pub fn place_ty(&self, f: &Function, p: &Place) -> TypeId {
        p.path.iter().fold(self.root_ty(f, p.root), |t, &proj| {
            self.project(t, proj).expect("verified place")
        })
    }
    /// Whether a value of this type is a struct that holds one pointer and
    /// nothing else, in structs of its own or not.
    pub fn holds_one_pointer(&self, ty: TypeId) -> bool {
        let Type::Struct(s) = self.types[ty.0] else {
            return false;
        };
        let mut held = (self.structs[s].fields.iter()).filter(|f| !self.zero_sized(f.ty));
        // A struct can't hold itself without a pointer in between.
        let (Some(only), None) = (held.next(), held.next()) else {
            return false;
        };
        matches!(self.types[only.ty.0], Type::Pointer(_)) || self.holds_one_pointer(only.ty)
    }
    /// Payload size is zero recursively; ownership and effects remain in core.
    pub fn zero_sized(&self, ty: TypeId) -> bool {
        fn visit(p: &Program, t: TypeId, path: &mut Vec<TypeId>) -> bool {
            if path.contains(&t) {
                return false;
            }
            match p.types[t.0] {
                Type::Unit => true,
                Type::Array(t, n) => n == 0 || visit(p, t, path),
                Type::Struct(s) => {
                    path.push(t);
                    let z = p.structs[s].fields.iter().all(|f| visit(p, f.ty, path));
                    path.pop();
                    z
                }
                // a union stores no tag: it is its payloads
                Type::Enum(e) if p.enums[e].untagged => {
                    path.push(t);
                    let z = p.enums[e]
                        .variants
                        .iter()
                        .all(|v| v.fields.iter().all(|&f| visit(p, f, path)));
                    path.pop();
                    z
                }
                // one variant at most is there, and has nothing to store
                Type::Enum(e) if p.enums[e].tag.is_none() => {
                    path.push(t);
                    let mut there = 0;
                    let z = p.enums[e].variants.iter().all(|v| {
                        let z = v.fields.iter().all(|&f| visit(p, f, path));
                        there += usize::from(!(z && v.never));
                        z && there < 2
                    });
                    path.pop();
                    z
                }
                _ => false,
            }
        }
        visit(self, ty, &mut Vec::new())
    }
    /// The one value with a runtime payload inside a value of `ty`, and the
    /// path to it: `ty` itself unless it is a struct, else, when exactly one
    /// of its fields is not zero-sized, that field's. A test harness
    /// observes a result through it, as Lean's run reports a result whose
    /// runtime payload is one value as that value.
    pub fn sole_payload(&self, ty: TypeId) -> Option<(Vec<Proj>, TypeId)> {
        let mut path = vec![];
        let mut t = ty;
        while let Type::Struct(s) = self.types[t.0] {
            let (i, field) = self.sole_field(self.structs[s].fields.iter().map(|f| f.ty))?;
            if path.len() > self.structs.len() {
                return None;
            }
            path.push(Proj::Field(i));
            t = field;
        }
        Some((path, t))
    }
    /// The width in bits of the declared tag of an enum.
    pub fn tag_bits(&self, e: usize) -> Option<u32> {
        match self.types[self.enums[e].tag?.0] {
            Type::U32 => Some(32),
            Type::Integer { bits, .. } => Some(bits),
            _ => unreachable!("a tag that is no integer"),
        }
    }

    /// The bit pattern of a declared tag for a variant.
    pub fn tag_value(&self, e: usize, variant: usize) -> u64 {
        self.enums[e]
            .tag_values
            .get(variant)
            .copied()
            .unwrap_or(variant as u64)
    }

    /// Whether some variant of the enum has a payload with bytes.
    pub fn has_payload(&self, e: usize) -> bool {
        let mut fields = self.enums[e].variants.iter().flat_map(|v| &v.fields);
        fields.any(|t| !self.zero_sized(*t))
    }
    /// The one field that is not zero-sized, with its position.
    fn sole_field(&self, fields: impl Iterator<Item = TypeId>) -> Option<(usize, TypeId)> {
        let mut live = fields.enumerate().filter(|&(_, t)| !self.zero_sized(t));
        let sole = live.next()?;
        live.next().is_none().then_some(sole)
    }
    /// The pointer that a value of the type is: a pointer or the address of a
    /// foreign function, alone or in structs whose other fields have no bytes,
    /// with the path to it. It is
    /// none in a struct declared with more than a pointer's alignment, which
    /// has bytes besides the pointer's.
    fn sole_pointer(&self, ty: TypeId) -> Option<(Vec<Proj>, TypeId)> {
        let (path, pointer) = self.sole_payload(ty)?;
        let word = u64::from(self.pointer_bits() / 8);
        let mut t = ty;
        for part in &path {
            if let (Type::Struct(s), Proj::Field(i)) = (&self.types[t.0], part) {
                let s = &self.structs[*s];
                // what lies in a cell gives no spare values (`cell.bytes`)
                if s.shared_writes || s.align.is_some_and(|n| n > word) {
                    return None;
                }
                t = s.fields[*i].ty;
            }
        }
        matches!(self.types[pointer.0], Type::Pointer(_) | Type::ForeignFn)
            .then_some((path, pointer))
    }
    /// An enum of two variants that C sees as a pointer: one has no runtime
    /// payload and the other's runtime payload is one pointer. It is stored as that
    /// pointer, which is null for the variant without one, since null is the
    /// one spare value of a pointer (`layout.enum.spare`). So `Option<Ptr<T>>`
    /// is a nullable C pointer (`trust.layout`).
    pub fn nullable(&self, e: usize) -> Option<Nullable> {
        let Enum {
            variants,
            untagged: false,
            tag: None,
            ..
        } = &self.enums[e]
        else {
            return None;
        };
        let [a, b] = variants.as_slice() else {
            return None;
        };
        let holds_nothing = |v: &Variant| v.fields.iter().all(|&t| self.zero_sized(t));
        let variant = match (holds_nothing(a), holds_nothing(b)) {
            (true, false) => 1,
            (false, true) => 0,
            _ => return None,
        };
        let (field, held) = self.sole_field(variants[variant].fields.iter().copied())?;
        let (rest, pointer) = self.sole_pointer(held)?;
        let mut path = vec![Proj::Payload { variant, field }];
        path.extend(rest);
        Some(Nullable { path, pointer })
    }
    /// The value C sees for a parameter or result of type `ty` of an
    /// imported function, and the path to it (`trust.import.types`): a
    /// tuple with one part that has a runtime form is that part, and an
    /// enum stored as a nullable pointer is that pointer. An `extern enum`
    /// without payloads is its tag. A struct that an import block declares is
    /// itself a C type.
    pub fn c_value(&self, ty: TypeId) -> (Vec<Proj>, TypeId) {
        if let Type::Enum(e) = self.types[ty.0]
            && let Some(n) = self.nullable(e)
        {
            return (n.path, n.pointer);
        }
        if let Type::Enum(e) = self.types[ty.0]
            && let Some(tag) = self.enums[e].tag
        {
            return match self.has_payload(e) {
                true => (vec![], ty),
                false => (vec![Proj::Tag], tag),
            };
        }
        if let Type::Struct(s) = self.types[ty.0]
            && self.structs[s].linkage.is_internal()
            && let Some((i, field)) = self.sole_field(self.structs[s].fields.iter().map(|f| f.ty))
        {
            let (rest, t) = self.c_value(field);
            let mut path = vec![Proj::Field(i)];
            path.extend(rest);
            return (path, t);
        }
        (vec![], ty)
    }
}

/// An enum that C sees as a pointer (`Program::nullable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Nullable {
    /// From the enum to the pointer, which starts at offset 0.
    pub path: Vec<Proj>,
    pub pointer: TypeId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum Index {
    Local(LocalId),
    Deref(LocalId),
    Literal(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct Static {
    pub name: String,
    pub ty: TypeId,
    /// The scalars it starts with, in order: a struct's are its fields', an
    /// array's its elements' and an enum's or a union's its payload's. Bytes
    /// that none of them names are unwritten.
    pub init: Vec<Operand>,
    /// The variant of each enum and union in it, in the same order.
    pub variants: Vec<usize>,
}
