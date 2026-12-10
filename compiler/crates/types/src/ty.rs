//! Types, each stored once.
//!
//! A `Ty` is a number. The types of declarations are stored in one
//! `Interner`, built before any body is checked and then only read; each
//! body adds the types only it needs to an interner of its own, layered on
//! top (`Types`). Two types are equal exactly when their numbers are, once
//! inference variables are resolved.

use proverb_resolve::ItemId;
use std::collections::HashMap;

#[derive(
    Clone,
    Copy,
    PartialEq,
    Eq,
    Hash,
    Debug,
    PartialOrd,
    Ord,
    Default,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct Ty(pub(crate) u32);

/// A list of types: a run in the list arena of an interner.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct List {
    start: u32,
    len: u32,
}

const LOCAL: u32 = 1 << 31;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

impl IntTy {
    pub const ALL: [IntTy; 12] = [
        IntTy::I8,
        IntTy::I16,
        IntTy::I32,
        IntTy::I64,
        IntTy::I128,
        IntTy::Isize,
        IntTy::U8,
        IntTy::U16,
        IntTy::U32,
        IntTy::U64,
        IntTy::U128,
        IntTy::Usize,
    ];

    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::I128 => "i128",
            IntTy::Isize => "isize",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::U128 => "u128",
            IntTy::Usize => "usize",
        }
    }

    pub fn from_name(s: &str) -> Option<IntTy> {
        IntTy::ALL.into_iter().find(|t| t.name() == s)
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Isize
        )
    }

    /// Width for the selected compilation target, never the compiler host.
    pub fn bits(self, target: proverb_target::Target) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 => 64,
            IntTy::I128 | IntTy::U128 => 128,
            IntTy::Isize | IntTy::Usize => target.pointer_width.bits(),
        }
    }

    pub fn min(self, target: proverb_target::Target) -> i128 {
        if self.signed() {
            proverb_core::IntegerValue::signed_min(self.bits(target))
        } else {
            0
        }
    }

    pub fn max(self, target: proverb_target::Target) -> u128 {
        proverb_core::IntegerValue::unsigned_max(self.bits(target) - u32::from(self.signed()))
    }

    pub fn fits_literal(
        self,
        magnitude: u128,
        negative: bool,
        target: proverb_target::Target,
    ) -> bool {
        if negative && magnitude != 0 {
            self.signed() && magnitude <= self.min(target).unsigned_abs()
        } else {
            magnitude <= self.max(target)
        }
    }
}

/// Standard types with compiler-recognized shape. Permission types require
/// their resolved declarations in the standard library.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Std {
    /// `Ptr<T>`: non-null, `Copy`, grants nothing (`types.ptr`), declared
    /// by rule in `std::mem` (`mod.std.builtin`)
    Ptr,
    /// The canonical standard lifetime capability, with one logical key.
    Alive,
    /// The primitive deed's carrier. Its value indices are checked by the
    /// typed charter checker in elaboration.
    Deed,
    /// The root permissions (`perm.root`), declared by rule in `std::perm`
    /// (`mod.std.builtin`).
    Abort,
    Heap,
    Globals,
    /// `Snap<T>`: a snapshot of a `T` value (`logic.capture`), logical,
    /// distinct from its model `ModelOf<T>`.
    Snap,
}

impl Std {
    pub fn name(self) -> &'static str {
        match self {
            Std::Ptr => "Ptr",
            Std::Alive => "Alive",
            Std::Deed => "Deed",
            Std::Abort => "Abort",
            Std::Heap => "Heap",
            Std::Globals => "Globals",
            Std::Snap => "Snap",
        }
    }

    pub fn params(self) -> usize {
        match self {
            Std::Ptr | Std::Alive | Std::Deed | Std::Snap => 1,
            Std::Abort | Std::Heap | Std::Globals => 0,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Kind {
    Int(IntTy),
    /// `f32` or `f64`, by width
    Float(u8),
    Bool,
    Char,
    /// `str`, which exists only behind a borrow
    Str,
    /// a tuple; `()` is the empty one
    Tuple(List),
    /// `[T; N]`, with `N` when it is a literal
    Array(Ty, Option<u64>),
    /// `[T]`, which exists only behind a borrow
    Slice(Ty),
    /// a struct, enum or union of the program, with its arguments
    Adt(ItemId, List),
    Std(Std, List),
    /// An abstract associated type: trait declaration, member token and
    /// [receiver, ordinary trait arguments]. Logical indices stay separate.
    Associated(ItemId, u32, List),
    /// the generic parameter with this position among the parameters in
    /// scope (an `impl`'s, then its function's)
    Param(u32),
    /// An opaque key introduced by a checked using binding in this body.
    ScopedIndex(u32, ItemId),
    /// `!`
    Never,
    /// an inference variable of the body being checked
    Var(u32),
    /// A type this stage does not know: a standard type with no
    /// declaration yet, a logical type, a closure. It agrees with every
    /// type, and nothing done with it is checked here.
    Unknown,
    /// A type that could not be found; an error has been reported. It
    /// agrees with every type, so that one mistake is reported once.
    Error,
    /// A local immutable logical binder used by an erased permission step call.
    LocalIndex(u32, ItemId),
    /// The logical natural numbers (`types.logical`).
    Nat,
    /// The logical integers; written `Int`.
    LogicInt,
    /// The type of propositions.
    Prop,
    /// `@P`, a proof. The proposition is outside type identity: whether two
    /// propositions are the same is the kernel's question, so every proof
    /// type agrees with every other here.
    Proof,
    /// `A -> B`, a logical function.
    Arrow(Ty, Ty),
}

impl Kind {
    /// A type with no runtime values: the logical numbers, propositions,
    /// proofs, logical functions and snapshots.
    pub fn logical(self) -> bool {
        matches!(
            self,
            Kind::Nat
                | Kind::LogicInt
                | Kind::Prop
                | Kind::Proof
                | Kind::Arrow(..)
                | Kind::Std(Std::Snap, _)
        )
    }
}

/// A hash for the compiler's own tables: a multiply and a rotate a word,
/// as rustc's `FxHasher`. Its input is never chosen against it.
#[derive(Default, Clone, Copy)]
pub struct FastHasher(u64);

impl std::hash::Hasher for FastHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.add(n as u64);
    }
    fn write_u32(&mut self, n: u32) {
        self.add(n as u64);
    }
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

impl FastHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

pub type FastMap<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<FastHasher>>;

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Interner {
    kinds: Vec<Kind>,
    #[serde(skip)]
    map: FastMap<Kind, u32>,
    lists: Vec<Ty>,
    #[serde(skip)]
    list_map: FastMap<Vec<Ty>, List>,
}

impl Interner {
    fn get(&self, kind: &Kind) -> Option<Ty> {
        self.map.get(kind).map(|&i| Ty(i))
    }

    fn add(&mut self, kind: Kind, tag: u32) -> Ty {
        if let Some(&i) = self.map.get(&kind) {
            return Ty(i);
        }
        let i = self.kinds.len() as u32 | tag;
        self.kinds.push(kind);
        self.map.insert(kind, i);
        Ty(i)
    }

    fn add_list(&mut self, tys: &[Ty], tag: u32) -> List {
        if let Some(&l) = self.list_map.get(tys) {
            return l;
        }
        let l = List {
            start: self.lists.len() as u32 | tag,
            len: tys.len() as u32,
        };
        self.lists.extend_from_slice(tys);
        self.list_map.insert(tys.to_vec(), l);
        l
    }

    fn kind(&self, t: Ty) -> Kind {
        self.kinds[(t.0 & !LOCAL) as usize]
    }

    fn list(&self, l: List) -> &[Ty] {
        let start = (l.start & !LOCAL) as usize;
        &self.lists[start..start + l.len as usize]
    }

    /// Store a type for the declarations.
    pub fn mk(&mut self, kind: Kind) -> Ty {
        self.add(kind, 0)
    }

    pub fn mk_list(&mut self, tys: &[Ty]) -> List {
        self.add_list(tys, 0)
    }

    pub fn global_kind(&self, t: Ty) -> Kind {
        debug_assert!(t.0 & LOCAL == 0);
        self.kind(t)
    }

    pub fn global_list(&self, l: List) -> &[Ty] {
        self.list(l)
    }

    /// The same type, made in this interner from one made in `from`.
    /// `memo` holds what was moved before, by `from`'s number.
    pub fn import(&mut self, from: &Interner, t: Ty, memo: &mut FastMap<u32, Ty>) -> Ty {
        import_type(
            self,
            View {
                global: from,
                local: from,
            },
            t,
            memo,
        )
    }

    pub(crate) fn contains(&self, ty: Ty) -> bool {
        (ty.0 as usize) < self.kinds.len()
    }

    /// A disk snapshot contains only a standalone arena. Reject invalid
    /// references and cycles before any of its types can be imported.
    pub(crate) fn standalone(&self) -> bool {
        let in_scope = |ty: Ty, bound: usize| (ty.0 as usize) < bound;
        self.kinds.iter().enumerate().all(|(i, kind)| {
            let list = |list: List| {
                let start = list.start as usize;
                start
                    .checked_add(list.len as usize)
                    .and_then(|end| self.lists.get(start..end))
                    .is_some_and(|list| list.iter().all(|ty| in_scope(*ty, i)))
            };
            match *kind {
                Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) | Kind::Associated(_, _, l) => {
                    list(l)
                }
                Kind::Array(ty, _) | Kind::Slice(ty) => in_scope(ty, i),
                Kind::Arrow(a, b) => in_scope(a, i) && in_scope(b, i),
                _ => true,
            }
        })
    }
}

/// The declarations' types, and a body's own on top.
pub struct Types<'g> {
    pub global: &'g Interner,
    local: Interner,
}

impl<'g> Types<'g> {
    pub fn new(global: &'g Interner) -> Types<'g> {
        Types {
            global,
            local: Interner::default(),
        }
    }

    /// The body's own types, to be read later with `View`.
    pub fn into_local(self) -> Interner {
        self.local
    }

    pub fn kind(&self, t: Ty) -> Kind {
        if t.0 & LOCAL != 0 {
            self.local.kind(t)
        } else {
            self.global.kind(t)
        }
    }

    pub fn list(&self, l: List) -> &[Ty] {
        if l.start & LOCAL != 0 {
            self.local.list(l)
        } else {
            self.global.list(l)
        }
    }

    pub fn mk(&mut self, kind: Kind) -> Ty {
        match self.global.get(&kind) {
            Some(t) => t,
            None => self.local.add(kind, LOCAL),
        }
    }

    pub fn mk_list(&mut self, tys: &[Ty]) -> List {
        match self.global.list_map.get(tys) {
            Some(&l) => l,
            None => self.local.add_list(tys, LOCAL),
        }
    }
}

/// The declarations' types and one body's, read after the body is checked.
#[derive(Clone, Copy)]
pub struct View<'a> {
    pub global: &'a Interner,
    pub local: &'a Interner,
}

impl View<'_> {
    pub fn kind(&self, t: Ty) -> Kind {
        if t.0 & LOCAL != 0 {
            self.local.kind(t)
        } else {
            self.global.kind(t)
        }
    }

    pub fn list(&self, l: List) -> &[Ty] {
        if l.start & LOCAL != 0 {
            self.local.list(l)
        } else {
            self.global.list(l)
        }
    }
}

/// Copy a structural type between stores, including across two builds'
/// declaration interners. Memo keys are scoped to the source view.
pub(crate) fn import_type(
    into: &mut impl Store,
    from: View<'_>,
    ty: Ty,
    memo: &mut FastMap<u32, Ty>,
) -> Ty {
    if let Some(&done) = memo.get(&ty.0) {
        return done;
    }
    fn list(
        into: &mut impl Store,
        from: View<'_>,
        list: List,
        memo: &mut FastMap<u32, Ty>,
    ) -> List {
        let parts: Vec<_> = from
            .list(list)
            .iter()
            .map(|ty| import_type(into, from, *ty, memo))
            .collect();
        into.mk_list(&parts)
    }
    let kind = match from.kind(ty) {
        Kind::Tuple(l) => Kind::Tuple(list(into, from, l, memo)),
        Kind::Array(e, n) => Kind::Array(import_type(into, from, e, memo), n),
        Kind::Slice(e) => Kind::Slice(import_type(into, from, e, memo)),
        Kind::Arrow(a, b) => Kind::Arrow(
            import_type(into, from, a, memo),
            import_type(into, from, b, memo),
        ),
        Kind::Adt(id, l) => Kind::Adt(id, list(into, from, l, memo)),
        Kind::Std(s, l) => Kind::Std(s, list(into, from, l, memo)),
        Kind::Associated(id, m, l) => Kind::Associated(id, m, list(into, from, l, memo)),
        k => k,
    };
    let moved = into.mk(kind);
    memo.insert(ty.0, moved);
    moved
}

/// Where types are made: the declarations' interner, or a body's.
pub trait Store {
    fn mk(&mut self, kind: Kind) -> Ty;
    fn mk_list(&mut self, tys: &[Ty]) -> List;
    fn kind(&self, t: Ty) -> Kind;
    fn len(&self, l: List) -> usize {
        l.len as usize
    }

    /// The `i`th type of a list.
    fn at(&self, l: List, i: usize) -> Ty;

    fn unit(&mut self) -> Ty {
        let l = self.mk_list(&[]);
        self.mk(Kind::Tuple(l))
    }

    /// Replace `Param(i)` by `args[i]`.
    fn subst(&mut self, ty: Ty, args: &[Ty]) -> Ty {
        if args.is_empty() {
            return ty;
        }
        let each = |s: &mut Self, l: List| {
            let n = s.len(l);
            let mut parts = Vec::with_capacity(n);
            for i in 0..n {
                let t = s.at(l, i);
                parts.push(s.subst(t, args));
            }
            s.mk_list(&parts)
        };
        match self.kind(ty) {
            Kind::Param(i) => args.get(i as usize).copied().unwrap_or(ty),
            Kind::Tuple(l) => {
                let l = each(self, l);
                self.mk(Kind::Tuple(l))
            }
            Kind::Array(e, n) => {
                let e = self.subst(e, args);
                self.mk(Kind::Array(e, n))
            }
            Kind::Slice(e) => {
                let e = self.subst(e, args);
                self.mk(Kind::Slice(e))
            }
            Kind::Arrow(a, b) => {
                let a = self.subst(a, args);
                let b = self.subst(b, args);
                self.mk(Kind::Arrow(a, b))
            }
            Kind::Adt(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Adt(id, l))
            }
            Kind::Std(s, l) => {
                let l = each(self, l);
                self.mk(Kind::Std(s, l))
            }
            Kind::Associated(id, m, l) => {
                let l = each(self, l);
                self.mk(Kind::Associated(id, m, l))
            }
            _ => ty,
        }
    }
}

impl Store for Interner {
    fn mk(&mut self, kind: Kind) -> Ty {
        Interner::mk(self, kind)
    }
    fn mk_list(&mut self, tys: &[Ty]) -> List {
        Interner::mk_list(self, tys)
    }
    fn kind(&self, t: Ty) -> Kind {
        self.global_kind(t)
    }
    fn at(&self, l: List, i: usize) -> Ty {
        self.global_list(l)[i]
    }
}

impl Store for Types<'_> {
    fn mk(&mut self, kind: Kind) -> Ty {
        Types::mk(self, kind)
    }
    fn mk_list(&mut self, tys: &[Ty]) -> List {
        Types::mk_list(self, tys)
    }
    fn kind(&self, t: Ty) -> Kind {
        Types::kind(self, t)
    }
    fn at(&self, l: List, i: usize) -> Ty {
        Types::list(self, l)[i]
    }
}
