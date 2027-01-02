//! Types, each stored once.
//!
//! A `Ty` is a number. The types of declarations are stored in one
//! `Interner`, built before any body is checked and then only read; each
//! body adds the types only it needs to an interner of its own, layered on
//! top (`Types`). Two types are equal exactly when their numbers are, once
//! inference variables are resolved.

use proverb_resolve::{FileId, ItemId};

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

impl List {
    /// Stands for any arguments of a standard type or a tuple in a key: the
    /// methods of `Ptr` are found by `Kind::Std(Std::Ptr, List::ANY)`, whatever
    /// `Ptr` they are called on.
    pub(crate) const ANY: List = List { start: 0, len: 0 };
}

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
            i128::MIN >> (128 - self.bits(target))
        } else {
            0
        }
    }

    pub fn max(self, target: proverb_target::Target) -> u128 {
        u128::MAX >> (128 - self.bits(target) + u32::from(self.signed()))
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
    /// `Static<T>`: the address of a value in the compiled program
    /// (`types.static`), `Copy`, declared by rule in `std::mem`
    Static,
    /// `Snap<T>`: a snapshot of a `T` value (`logic.capture`), logical,
    /// distinct from its model `ModelOf<T>`.
    Snap,
}

impl Std {
    pub fn name(self) -> &'static str {
        match self {
            Std::Ptr => "Ptr",
            Std::Static => "Static",
            Std::Snap => "Snap",
        }
    }

    pub fn params(self) -> usize {
        match self {
            Std::Ptr | Std::Static | Std::Snap => 1,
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
    /// `[T; N]`; the length is a const argument
    Array(Ty, Ty),
    /// `[T]`, which exists only behind a borrow
    Slice(Ty),
    /// a struct, enum or union of the program, with its arguments
    Adt(ItemId, List),
    Std(Std, List),
    /// An abstract associated type: trait declaration, member token,
    /// [receiver, ordinary trait arguments], and the arguments of the
    /// member's own logical parameters (`Inside<k>`), which are part of
    /// its identity (`gen.assoc`).
    Associated(ItemId, u32, List, List),
    /// the generic parameter with this position among the parameters in
    /// scope (an `impl`'s, then its function's)
    Param(u32),
    /// An opaque key introduced by a checked using binding in this body.
    ScopedIndex(u32, ItemId),
    /// The key of the `using` block at this node, of a logical type that
    /// is not opaque (a parameter's `<S as Scope>::Key`), as an index
    /// argument (`ops.using.key`, `gen.assoc`).
    ScopeKey(u32),
    /// Component `i` of the key of a tuple of scopes, itself a
    /// [`Kind::ScopeKey`] or such a component (`gen.scope.tuple`).
    KeyPart(Ty, u32),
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
    /// A numeral given as a logical type argument (`types.param.index`),
    /// `Right<7>`, or the number a const argument stands for
    /// (`types.arg.const`), an array's length included. Two are the same
    /// argument when they are the same number.
    Numeral(u64),
    /// A logical constant named as a logical type argument
    /// (`const.logical`, `types.param.index`): `Grant<T, a, FULL>`. Two
    /// are the same argument when they name the same constant.
    Constant(ItemId),
    /// In a function's signature, its `i`th parameter written as a
    /// logical type argument (`types.param.index`): `share: &Share<C, at,
    /// value>` after `at: Asset<C>, value: C`. A call replaces it by its
    /// argument, a body by the parameter's local.
    ValueParam(u32),
    /// In a body, a logical local written as a logical type argument, by
    /// its declaration (`types.param.index`).
    LocalTerm(u32),
    /// In a struct's field type, its `i`th field written as a logical
    /// type argument (`t: Token<k>`, `types.param.index`). A use of the
    /// field replaces it by what that field is there.
    FieldParam(u32),
    /// A tuple type's `i`th component written as a logical type argument
    /// of a later component (`(at: Asset<C>, share: Share<C, at, s>)`,
    /// a function's named results included; `types.tuple.dependent`).
    /// `depth` counts the tuple types between the mention and the tuple
    /// it names: 0 for the tuple whose component holds it. Every tuple
    /// type binds its components, so names are not part of a type and two
    /// tuple types that differ only in names are the same. A value of the
    /// tuple replaces each by what that component is there.
    Component(u32, u32),
    /// In a body, the logical argument written at this syntax node of a
    /// call, where the callee's signature writes that parameter as a
    /// logical type argument and the argument is no name
    /// (`Share::create(R::empty(), ..)` gives a `Share<R, at, R::empty()>`).
    /// Two are the same argument when they are the same node.
    ArgTerm(u32),
    /// In a body, field `field` of the value written at the syntax node
    /// `base`, where another field's type writes it as a logical type
    /// argument (`types.param.index`): `&record.owned` is a `&Share<R,
    /// record.asset, record.stake>`. `ty` is that field's type there. Core
    /// compares it with the other argument, as an `ArgTerm`.
    FieldOf(u32, u32, Ty),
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
    /// `Any<|S: B, ..| -> Body>` (`gen.any.type`): its binders, each a
    /// `Hidden` or a `HiddenValue`, in order, and its body, in which a
    /// binder is a `BoundVar`. Bounds are sorted, so two equal trait value
    /// types are one type.
    Any(List, Ty),
    /// A type binder of a trait value type: its bound's traits (`Trait`),
    /// sorted by declaration, then its associated-type equalities
    /// (`Equal`), and its classes (`HIDDEN_*`).
    Hidden(List, u8),
    /// A logical binder of a trait value type, with its type.
    HiddenValue(Ty),
    /// A trait of a binder's bound, with its arguments after the receiver,
    /// which is the binder. Only in a `Hidden`'s list.
    Trait(ItemId, List),
    /// `<S as Tr>::N = U` in a binder's bound. Only in a `Hidden`'s list.
    Equal(Ty, Ty),
    /// A binder of a trait value type in its body or bounds: how many
    /// trait value types out from the innermost one around it, and its
    /// position there.
    BoundVar(u32, u32),
    /// `fn(P1, .., Pn) -> R` (`fn.pointer`), or `extern fn(..) -> R` when
    /// the flag is set (`fn.pointer.extern`): its parameters, each a type
    /// or a `Lent` one, then the entries of its `needs` and of its `gives`,
    /// each an `Entry`, and its result.
    FnPtr(List, Ty, bool),
    /// A parameter of a function pointer type passed by `&` or, when the
    /// flag is set, by `&mut`. Only in a `FnPtr`'s parameter list.
    Lent(Ty, bool),
    /// `Some<|S: B, ..| -> Body>` as written (`gen.some.type`), as `Any`
    /// is: its binders, each a `Hidden`, and its body. The position it is
    /// written in replaces its binders (`gen.some.param`,
    /// `gen.some.result`, `gen.some.let`), so no signature or checked body
    /// holds one.
    Some(List, Ty),
    /// An opaque type (`gen.some.opaque`): binder `k` of the `Some` types
    /// in a function's result, counted through the result type, at the
    /// generic arguments of a call. Two are the same type exactly when
    /// the function, the binder and every argument are
    /// (`gen.some.identity`).
    Opaque(crate::items::FnId, u32, List),
    /// An entry of a function pointer type's contract, of `gives` when the
    /// flag is set and else of `needs`: a type or a `Lent` one. Only in a
    /// `FnPtr`'s list, after the parameters.
    Entry(Ty, bool),
}

/// A type binder's bound includes `?Discard`.
pub const HIDDEN_LINEAR: u8 = 1;
/// A type binder's bound includes `Copy`.
pub const HIDDEN_COPY: u8 = 2;
/// A type binder's bound includes `Logical`.
pub const HIDDEN_LOGICAL: u8 = 4;
/// A type binder's bound includes `?Send`.
pub const HIDDEN_LOCAL: u8 = 8;

impl Kind {
    /// The number that a const argument is.
    pub fn number(self) -> Option<u64> {
        match self {
            Kind::Numeral(n) => Some(n),
            _ => None,
        }
    }

    // Index the methods of sequences, tuples, `Ptr` and `Snap` by
    // constructor. A call checks an array's length and element against the
    // selected signature, and the other arguments against each
    // implementation's receiver.
    pub(crate) fn method_key(self) -> Self {
        match self {
            Self::Param(_) => Self::Param(0),
            Self::Array(..) => Self::Array(Ty(0), Ty(0)),
            Self::Slice(_) => Self::Slice(Ty(0)),
            Self::Tuple(_) => Self::Tuple(List::ANY),
            Self::Std(s, _) => Self::Std(s, List::ANY),
            _ => self,
        }
    }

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

    /// Whether every type this one is made of passes: `list` for a list of
    /// them, `one` for a single one.
    pub(crate) fn parts_all(self, list: impl Fn(List) -> bool, one: impl Fn(Ty) -> bool) -> bool {
        match self {
            Kind::Tuple(l)
            | Kind::Adt(_, l)
            | Kind::Std(_, l)
            | Kind::Hidden(l, _)
            | Kind::Opaque(_, _, l)
            | Kind::Trait(_, l) => list(l),
            Kind::Associated(_, _, l, own) => list(l) && list(own),
            Kind::Any(l, ty) | Kind::Some(l, ty) | Kind::FnPtr(l, ty, _) => list(l) && one(ty),
            Kind::FieldOf(_, _, ty)
            | Kind::KeyPart(ty, _)
            | Kind::Slice(ty)
            | Kind::HiddenValue(ty)
            | Kind::Lent(ty, _)
            | Kind::Entry(ty, _) => one(ty),
            Kind::Array(a, b) | Kind::Arrow(a, b) | Kind::Equal(a, b) => one(a) && one(b),
            _ => true,
        }
    }

    /// Immediate children, including logical arguments and associated type arguments.
    pub(crate) fn parts<'a>(self, list: impl Fn(List) -> &'a [Ty]) -> Vec<Ty> {
        let parts = std::cell::RefCell::new(Vec::new());
        self.parts_all(
            |l| {
                parts.borrow_mut().extend_from_slice(list(l));
                true
            },
            |ty| {
                parts.borrow_mut().push(ty);
                true
            },
        );
        parts.into_inner()
    }

    /// [`Types::settled`], from the parts.
    fn settled<'a>(self, list: impl Fn(List) -> &'a [Ty], settled: impl Fn(Ty) -> bool) -> bool {
        !matches!(self, Kind::Associated(..) | Kind::Var(_))
            && self.parts_all(|l| list(l).iter().all(|t| settled(*t)), &settled)
    }
}

/// Which named values a substitution of logical type arguments replaces
/// (`types.param.index`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Named {
    Value,
    Field,
    /// the components of the tuple type being opened, `Component(0, i)`
    Component,
}

pub use proverb_syntax::hash::{FastHasher, FastMap};

#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct Interner {
    kinds: Vec<Kind>,
    /// Which types are settled ([`Types::settled`]). Empty in an arena that
    /// was read back, where no type counts as settled.
    #[serde(skip)]
    settled: Vec<bool>,
    #[serde(skip)]
    map: FastMap<Kind, u32>,
    lists: Vec<Ty>,
    #[serde(skip)]
    list_map: FastMap<Vec<Ty>, List>,
    /// Where each trait value type made here is first written: its file
    /// and the closure-type node that names its binders. The checks of the
    /// whole type that need every declaration (`gen.any.layout`) report
    /// there, with the binders' names.
    pub(crate) written: Vec<(Ty, FileId, u32)>,
    /// the types in `written`, rebuilt when it was read back
    #[serde(skip)]
    written_seen: FastMap<Ty, ()>,
}

impl Interner {
    /// Read-only inputs to signature merging, as after portable decoding.
    pub(crate) fn for_replay(&self) -> Self {
        Self {
            kinds: self.kinds.clone(),
            lists: self.lists.clone(),
            written: self.written.clone(),
            ..Self::default()
        }
    }

    fn get(&self, kind: &Kind) -> Option<Ty> {
        self.map.get(kind).map(|&i| Ty(i))
    }

    /// Add a type that is not here yet.
    fn add(&mut self, kind: Kind, tag: u32, settled: bool) -> Ty {
        let i = self.kinds.len() as u32 | tag;
        if self.settled.len() == self.kinds.len() {
            self.settled.push(settled);
        }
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

    fn settled(&self, t: Ty) -> bool {
        let at = (t.0 & !LOCAL) as usize;
        self.settled.get(at).is_some_and(|settled| *settled)
    }

    fn list(&self, l: List) -> &[Ty] {
        let start = (l.start & !LOCAL) as usize;
        &self.lists[start..start + l.len as usize]
    }

    /// Store a type for the declarations.
    pub fn mk(&mut self, kind: Kind) -> Ty {
        if let Some(t) = self.get(&kind) {
            return t;
        }
        let settled = kind.settled(|l| self.list(l), |t| self.settled(t));
        self.add(kind, 0, settled)
    }

    pub fn mk_list(&mut self, tys: &[Ty]) -> List {
        self.add_list(tys, 0)
    }

    pub(crate) fn mentions_parameter(&self, t: Ty) -> bool {
        let kind = self.global_kind(t);
        matches!(kind, Kind::Param(_))
            || !kind.parts_all(
                |l| {
                    self.global_list(l)
                        .iter()
                        .all(|&t| !self.mentions_parameter(t))
                },
                |t| !self.mentions_parameter(t),
            )
    }

    pub fn global_kind(&self, t: Ty) -> Kind {
        debug_assert!(t.0 & LOCAL == 0);
        self.kind(t)
    }

    /// The kind of a type of the declarations; none for one that a body made
    /// for itself.
    pub fn shared_kind(&self, t: Ty) -> Option<Kind> {
        (t.0 & LOCAL == 0).then(|| self.kind(t))
    }

    pub fn global_list(&self, l: List) -> &[Ty] {
        self.list(l)
    }

    /// The same type, made in this interner from one made in `from`.
    /// `memo` holds what was moved before, by `from`'s number.
    pub fn import(&mut self, from: &Interner, t: Ty, memo: &mut FastMap<u32, Ty>) -> Ty {
        self.import_part(from, t, memo, 0)
    }

    /// `import`, with each function an opaque type names moved `fn_base`
    /// on, as the functions of a merged part are.
    pub fn import_part(
        &mut self,
        from: &Interner,
        t: Ty,
        memo: &mut FastMap<u32, Ty>,
        fn_base: u32,
    ) -> Ty {
        import_moved(
            self,
            View {
                global: from,
                local: from,
            },
            t,
            memo,
            fn_base,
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
            kind.parts_all(list, |ty| in_scope(ty, i))
        })
    }

    /// Rewrite every declaration a standalone arena names, and the member
    /// token of each associated type with it; none if `f` fails for one.
    /// Stored results name declarations by identity (RFC 0056), so the
    /// arena is rewritten on the way out and on the way in. The arena's
    /// lookup tables are dropped: it is only read after this.
    ///
    /// Some types of a body name a syntax node of its function: a scope's
    /// key, a local, an argument. `node` moves them with the body, which is
    /// the same after an edit above it, but not in the same place. Every
    /// kind is listed, so that a new one has to say whether it does.
    pub(crate) fn map_items(
        &mut self,
        node: impl Fn(u32) -> Option<u32>,
        f: &mut impl FnMut(ItemId, Option<&mut u32>) -> Option<ItemId>,
        fns: &mut impl FnMut(crate::items::FnId) -> Option<crate::items::FnId>,
    ) -> Option<()> {
        self.map.clear();
        self.list_map.clear();
        for kind in &mut self.kinds {
            match kind {
                Kind::ScopedIndex(at, id) | Kind::LocalIndex(at, id) => {
                    *at = node(*at)?;
                    *id = f(*id, None)?;
                }
                // an index written as a term is copied with its nodes
                Kind::ScopeKey(at)
                | Kind::LocalTerm(at)
                | Kind::ArgTerm(at)
                | Kind::FieldOf(at, ..) => *at = node(*at)?,
                Kind::Adt(id, _) | Kind::Trait(id, _) | Kind::Constant(id) => {
                    *id = f(*id, None)?;
                }
                Kind::Associated(id, token, ..) => *id = f(*id, Some(token))?,
                Kind::Opaque(id, _, _) => *id = fns(*id)?,
                Kind::Int(_)
                | Kind::Float(_)
                | Kind::Bool
                | Kind::Char
                | Kind::Str
                | Kind::Tuple(_)
                | Kind::Array(..)
                | Kind::Slice(_)
                | Kind::Std(..)
                | Kind::Param(_)
                | Kind::Never
                | Kind::Var(_)
                | Kind::Unknown
                | Kind::Error
                | Kind::Numeral(_)
                | Kind::ValueParam(_)
                | Kind::FieldParam(_)
                | Kind::Component(..)
                | Kind::KeyPart(..)
                | Kind::Nat
                | Kind::LogicInt
                | Kind::Prop
                | Kind::Proof
                | Kind::Arrow(..)
                | Kind::Some(..)
                | Kind::Any(..)
                | Kind::Hidden(..)
                | Kind::HiddenValue(_)
                | Kind::Equal(..)
                | Kind::BoundVar(..)
                | Kind::FnPtr(..)
                | Kind::Lent(..)
                | Kind::Entry(..) => {}
            }
        }
        Some(())
    }
}

/// The declarations' types, and a body's own on top.
pub struct Types<'g> {
    pub global: &'g Interner,
    local: Interner,
}

impl<'g> Types<'g> {
    /// These types as they are now, to read.
    pub(crate) fn view(&self) -> View<'_> {
        View {
            global: self.global,
            local: &self.local,
        }
    }

    /// The trait value types this body wrote that the declarations do not
    /// hold, with where each is first written.
    pub(crate) fn written_here(&self) -> &[(Ty, FileId, u32)] {
        &self.local.written
    }

    pub fn new(global: &'g Interner) -> Types<'g> {
        Types {
            global,
            local: Interner::default(),
        }
    }

    /// The declarations' types with a body's own on top, to make more of
    /// the body's own.
    pub fn resume(global: &'g Interner, local: Interner) -> Types<'g> {
        Types { global, local }
    }

    /// The body's own types, to be read later with `View`.
    /// Types over `global`, adding to the local types of a body.
    pub fn with_local(global: &'g Interner, local: Interner) -> Types<'g> {
        Types { global, local }
    }

    pub fn local(&self) -> &Interner {
        &self.local
    }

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
        if let Some(t) = self.global.get(&kind) {
            return t;
        }
        if let Some(t) = self.local.get(&kind) {
            return t;
        }
        let settled = kind.settled(|l| self.list(l), |t| self.settled(t));
        self.local.add(kind, LOCAL, settled)
    }

    /// Whether nothing in `t` is an associated type or an inference
    /// variable, so that resolving either leaves `t` as it is. A type may
    /// be settled where this says no, and never the other way round.
    pub fn settled(&self, t: Ty) -> bool {
        if t.0 & LOCAL != 0 {
            self.local.settled(t)
        } else {
            self.global.settled(t)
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
    import_moved(into, from, ty, memo, 0)
}

/// `import_type`, with each function an opaque type names moved
/// `fn_base` further on: a part's functions follow those already merged.
fn import_moved(
    into: &mut impl Store,
    from: View<'_>,
    ty: Ty,
    memo: &mut FastMap<u32, Ty>,
    fn_base: u32,
) -> Ty {
    if let Some(&done) = memo.get(&ty.0) {
        return done;
    }
    let list = |into: &mut _, from: View<'_>, list: List, memo: &mut FastMap<u32, Ty>| {
        let parts: Vec<_> = from
            .list(list)
            .iter()
            .map(|ty| import_moved(into, from, *ty, memo, fn_base))
            .collect();
        Store::mk_list(into, &parts)
    };
    let import_type = |into: &mut _, from: View<'_>, ty: Ty, memo: &mut FastMap<u32, Ty>| {
        import_moved(into, from, ty, memo, fn_base)
    };
    let kind = match from.kind(ty) {
        Kind::Tuple(l) => Kind::Tuple(list(into, from, l, memo)),
        Kind::Array(e, n) => Kind::Array(
            import_type(into, from, e, memo),
            import_type(into, from, n, memo),
        ),
        Kind::Slice(e) => Kind::Slice(import_type(into, from, e, memo)),
        Kind::Arrow(a, b) => Kind::Arrow(
            import_type(into, from, a, memo),
            import_type(into, from, b, memo),
        ),
        Kind::Adt(id, l) => Kind::Adt(id, list(into, from, l, memo)),
        Kind::Std(s, l) => Kind::Std(s, list(into, from, l, memo)),
        Kind::Associated(id, m, l, own) => Kind::Associated(
            id,
            m,
            list(into, from, l, memo),
            list(into, from, own, memo),
        ),
        Kind::Any(l, body) => Kind::Any(
            list(into, from, l, memo),
            import_type(into, from, body, memo),
        ),
        Kind::Some(l, body) => Kind::Some(
            list(into, from, l, memo),
            import_type(into, from, body, memo),
        ),
        Kind::Opaque(f, k, l) => Kind::Opaque(
            crate::items::FnId(f.0 + fn_base),
            k,
            list(into, from, l, memo),
        ),
        Kind::Hidden(l, flags) => Kind::Hidden(list(into, from, l, memo), flags),
        Kind::HiddenValue(t) => Kind::HiddenValue(import_type(into, from, t, memo)),
        Kind::FnPtr(l, r, ext) => Kind::FnPtr(
            list(into, from, l, memo),
            import_type(into, from, r, memo),
            ext,
        ),
        Kind::FieldOf(base, field, t) => {
            Kind::FieldOf(base, field, import_type(into, from, t, memo))
        }
        Kind::KeyPart(t, i) => Kind::KeyPart(import_type(into, from, t, memo), i),
        Kind::Lent(t, m) => Kind::Lent(import_type(into, from, t, memo), m),
        Kind::Entry(t, m) => Kind::Entry(import_type(into, from, t, memo), m),
        Kind::Trait(id, l) => Kind::Trait(id, list(into, from, l, memo)),
        Kind::Equal(a, b) => Kind::Equal(
            import_type(into, from, a, memo),
            import_type(into, from, b, memo),
        ),
        k => k,
    };
    let moved = into.mk(kind);
    memo.insert(ty.0, moved);
    moved
}

/// A function pointer type as it is written (`syntax.type`): `shown` is the
/// text of each part of its list `parts`, and `result` that of its result
/// `ret`, empty for `()`.
pub(crate) fn pointer_text(
    ext: &str,
    store: &impl Store,
    parts: List,
    shown: &[String],
    ret: Ty,
    result: &str,
) -> String {
    let of = |entry: Option<bool>| {
        (shown.iter().enumerate())
            .filter(|&(i, _)| match store.kind(store.at(parts, i)) {
                Kind::Entry(_, gives) => entry == Some(gives),
                _ => entry.is_none(),
            })
            .map(|(_, s)| s.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut out = format!("{ext}fn({})", of(None));
    if !result.is_empty() {
        // the contract after a result is the outer type's
        let own = matches!(store.kind(ret), Kind::FnPtr(l, ..)
            if (0..store.len(l)).any(|i| matches!(store.kind(store.at(l, i)), Kind::Entry(..))));
        out += &if own {
            format!(" -> ({result})")
        } else {
            format!(" -> {result}")
        };
    }
    for (word, gives) in [("needs", false), ("gives", true)] {
        let entries = of(Some(gives));
        if !entries.is_empty() {
            out += &format!(" {word}({entries})");
        }
    }
    out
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

    /// Record where a trait value type is written, the first time.
    fn written(&mut self, ty: Ty, file: FileId, node: u32);

    fn unit(&mut self) -> Ty {
        let l = self.mk_list(&[]);
        self.mk(Kind::Tuple(l))
    }

    /// Replace each `ValueParam(i)` by `values[i]` (`types.param.index`).
    fn subst_values(&mut self, ty: Ty, values: &[Ty]) -> Ty {
        self.subst_indices(ty, values, Named::Value)
    }

    /// Replace each `FieldParam(i)` by `values[i]` (`types.param.index`).
    fn subst_fields(&mut self, ty: Ty, values: &[Ty]) -> Ty {
        self.subst_indices(ty, values, Named::Field)
    }

    /// The parts of the tuple type whose parts are `parts`, with each
    /// `Component(0, i)` replaced by `values[i]` (`types.tuple.dependent`):
    /// what each part's type is in a value whose components are
    /// `values`. A mention of a tuple further out moves one tuple in.
    fn open_tuple(&mut self, parts: &[Ty], values: &[Ty]) -> Vec<Ty> {
        parts
            .iter()
            .map(|&t| self.subst_at(t, values, Named::Component, 0))
            .collect()
    }

    /// A tuple type with each `Component(0, i)` of its parts replaced by
    /// `values[i]`; any other type unchanged.
    fn subst_components(&mut self, ty: Ty, values: &[Ty]) -> Ty {
        match self.kind(ty) {
            Kind::Tuple(l) if !values.is_empty() => {
                let parts: Vec<Ty> = (0..self.len(l)).map(|i| self.at(l, i)).collect();
                let parts = self.open_tuple(&parts, values);
                let l = self.mk_list(&parts);
                self.mk(Kind::Tuple(l))
            }
            _ => ty,
        }
    }

    fn subst_indices(&mut self, ty: Ty, values: &[Ty], named: Named) -> Ty {
        self.subst_at(ty, values, named, 0)
    }

    /// `depth`: the tuple types entered since the start, for `Component`.
    fn subst_at(&mut self, ty: Ty, values: &[Ty], named: Named, depth: u32) -> Ty {
        if values.is_empty() {
            return ty;
        }
        let each = |s: &mut Self, l: List, depth: u32| {
            let parts: Vec<Ty> = (0..s.len(l))
                .map(|i| {
                    let t = s.at(l, i);
                    s.subst_at(t, values, named, depth)
                })
                .collect();
            s.mk_list(&parts)
        };
        match self.kind(ty) {
            Kind::ValueParam(i) if named == Named::Value => {
                values.get(i as usize).copied().unwrap_or(ty)
            }
            Kind::FieldParam(i) if named == Named::Field => {
                values.get(i as usize).copied().unwrap_or(ty)
            }
            Kind::Component(d, i) if named == Named::Component && d == depth => {
                values.get(i as usize).copied().unwrap_or(ty)
            }
            // a tuple further out: the opened one no longer stands between
            Kind::Component(d, i) if named == Named::Component && d > depth => {
                self.mk(Kind::Component(d - 1, i))
            }
            Kind::Tuple(l) => {
                let inner = if named == Named::Component {
                    depth + 1
                } else {
                    depth
                };
                let l = each(self, l, inner);
                self.mk(Kind::Tuple(l))
            }
            Kind::Array(e, n) => {
                let e = self.subst_at(e, values, named, depth);
                let n = self.subst_at(n, values, named, depth);
                self.mk(Kind::Array(e, n))
            }
            Kind::Slice(e) => {
                let e = self.subst_at(e, values, named, depth);
                self.mk(Kind::Slice(e))
            }
            Kind::Lent(t, m) => {
                let t = self.subst_at(t, values, named, depth);
                self.mk(Kind::Lent(t, m))
            }
            Kind::Entry(t, g) => {
                let t = self.subst_at(t, values, named, depth);
                self.mk(Kind::Entry(t, g))
            }
            Kind::Adt(id, l) => {
                let l = each(self, l, depth);
                self.mk(Kind::Adt(id, l))
            }
            Kind::Std(st, l) => {
                let l = each(self, l, depth);
                self.mk(Kind::Std(st, l))
            }
            Kind::Associated(id, m, l, own) => {
                let l = each(self, l, depth);
                let own = each(self, own, depth);
                self.mk(Kind::Associated(id, m, l, own))
            }
            _ => ty,
        }
    }

    /// Replace each associated type member's own logical parameter,
    /// `LocalIndex(decls[i], _)` for an opaque key and `LocalTerm(decls[i])`
    /// for any other, by `values[i]`: an implementation's
    /// value of the member (`type Inside<k> = Ref<k, T>`) at the index
    /// arguments of a projection (`gen.assoc`).
    fn subst_own(&mut self, ty: Ty, decls: &[u32], values: &[Ty]) -> Ty {
        if decls.is_empty() {
            return ty;
        }
        let each = |s: &mut Self, l: List| {
            let parts: Vec<Ty> = (0..s.len(l))
                .map(|i| {
                    let t = s.at(l, i);
                    s.subst_own(t, decls, values)
                })
                .collect();
            s.mk_list(&parts)
        };
        match self.kind(ty) {
            Kind::LocalIndex(decl, _) | Kind::LocalTerm(decl) => decls
                .iter()
                .position(|&d| d == decl)
                .and_then(|i| values.get(i).copied())
                .unwrap_or(ty),
            Kind::Tuple(l) => {
                let l = each(self, l);
                self.mk(Kind::Tuple(l))
            }
            Kind::Array(e, n) => {
                let e = self.subst_own(e, decls, values);
                let n = self.subst_own(n, decls, values);
                self.mk(Kind::Array(e, n))
            }
            Kind::Slice(e) => {
                let e = self.subst_own(e, decls, values);
                self.mk(Kind::Slice(e))
            }
            Kind::Lent(t, m) => {
                let t = self.subst_own(t, decls, values);
                self.mk(Kind::Lent(t, m))
            }
            Kind::Entry(t, g) => {
                let t = self.subst_own(t, decls, values);
                self.mk(Kind::Entry(t, g))
            }
            Kind::Adt(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Adt(id, l))
            }
            Kind::Std(st, l) => {
                let l = each(self, l);
                self.mk(Kind::Std(st, l))
            }
            Kind::Associated(id, m, l, own) => {
                let l = each(self, l);
                let own = each(self, own);
                self.mk(Kind::Associated(id, m, l, own))
            }
            _ => ty,
        }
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
                let n = self.subst(n, args);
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
            Kind::Associated(id, m, l, own) => {
                let l = each(self, l);
                let own = each(self, own);
                self.mk(Kind::Associated(id, m, l, own))
            }
            // a binder is not a parameter: only the parameters around the
            // trait value type are replaced
            Kind::Any(l, body) => {
                let l = each(self, l);
                let body = self.subst(body, args);
                self.mk(Kind::Any(l, body))
            }
            Kind::Some(l, body) => {
                let l = each(self, l);
                let body = self.subst(body, args);
                self.mk(Kind::Some(l, body))
            }
            Kind::Opaque(f, k, l) => {
                let l = each(self, l);
                self.mk(Kind::Opaque(f, k, l))
            }
            Kind::Hidden(l, flags) => {
                let l = each(self, l);
                self.mk(Kind::Hidden(l, flags))
            }
            Kind::HiddenValue(t) => {
                let t = self.subst(t, args);
                self.mk(Kind::HiddenValue(t))
            }
            Kind::FnPtr(l, r, ext) => {
                let l = each(self, l);
                let r = self.subst(r, args);
                self.mk(Kind::FnPtr(l, r, ext))
            }
            Kind::Lent(t, m) => {
                let t = self.subst(t, args);
                self.mk(Kind::Lent(t, m))
            }
            Kind::Entry(t, g) => {
                let t = self.subst(t, args);
                self.mk(Kind::Entry(t, g))
            }
            Kind::Trait(id, l) => {
                let l = each(self, l);
                self.mk(Kind::Trait(id, l))
            }
            Kind::Equal(a, b) => {
                let a = self.subst(a, args);
                let b = self.subst(b, args);
                self.mk(Kind::Equal(a, b))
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
    fn written(&mut self, ty: Ty, file: FileId, node: u32) {
        if self.written_seen.len() != self.written.len() {
            self.written_seen = self.written.iter().map(|&(t, _, _)| (t, ())).collect();
        }
        if self.written_seen.insert(ty, ()).is_none() {
            self.written.push((ty, file, node));
        }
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
    fn written(&mut self, ty: Ty, file: FileId, node: u32) {
        // a type the declarations hold was recorded with them
        if ty.0 & LOCAL != 0 {
            Store::written(&mut self.local, ty, file, node);
        }
    }
}

/// What an [`Interner`] leaves out where it is written and needs to go on
/// making types, with those it has keeping their numbers.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct Resume {
    lists: Vec<List>,
    settled: Vec<bool>,
}

impl Interner {
    pub(crate) fn to_resume(&self) -> Resume {
        let mut lists: Vec<_> = self.list_map.values().copied().collect();
        lists.sort_unstable_by_key(|l| (l.start, l.len));
        Resume {
            lists,
            settled: self.settled.clone(),
        }
    }

    /// Go on in an interner that was read back. `None` when `resume` is not
    /// of this one.
    pub(crate) fn resume(&mut self, resume: Resume) -> Option<()> {
        self.settled = resume.settled;
        self.map = self.kinds.iter().copied().zip(0..).collect();
        for list in resume.lists {
            let start = list.start as usize;
            let end = start.checked_add(list.len as usize)?;
            self.list_map
                .insert(self.lists.get(start..end)?.to_vec(), list);
        }
        Some(())
    }
}
