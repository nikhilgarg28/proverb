//! The core calculus (chapter 13 of the specification), as data.
//!
//! This is the fragment the Lean model covers, constructor for constructor.
//! The serialized form is described in `SCHEMA.md`.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub enum Mode {
    #[default]
    Val,
    Shr,
    Mut,
}

/// A logical term.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Nat(u64),
    /// Logical naturals beyond the compact representation, serialized as decimal.
    BigNat(#[serde(with = "decimal_nat")] num_bigint::BigUint),
    Bool(bool),
    Const(String),
    App(Box<Term>, Box<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    Int(u32),
    SInt(u32),
    Bool,
    Unit,
    Ptr(Box<Ty>),
    Named(String),
    Indexed(String, Vec<Term>),
    Array(Box<Ty>, u64),
    Slice(Box<Ty>),
    FnPtr(Vec<(Mode, Ty)>, Box<Ty>),
    ExternFn(Vec<Ty>, Box<Ty>),
    /// A permission type `K(index)`.
    Perm(String, Term),
    /// `Ref<k, T>`, or with `true`, `RefMut<k, T>`.
    Ref(Term, bool, Box<Ty>),
}

impl Ty {
    /// The declaration a named or indexed type refers to.
    pub fn decl_name(&self) -> Option<&str> {
        match self {
            Self::Named(n) | Self::Indexed(n, _) => Some(n),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Place {
    Loc(String),
    Field(String, String),
    Elem(Root, Ix),
    Range(Root, Ix, Ix),
    Stat(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Root {
    Loc(String),
    Stat(String),
}
impl Root {
    pub fn name(&self) -> &str {
        match self {
            Self::Loc(x) | Self::Stat(x) => x,
        }
    }
    pub fn place(&self) -> Place {
        match self {
            Self::Loc(x) => Place::Loc(x.clone()),
            Self::Stat(x) => Place::Stat(x.clone()),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ix {
    Loc(String),
    Lit(u64),
}

impl Place {
    pub fn is_static(&self) -> bool {
        matches!(
            self,
            Self::Stat(_) | Self::Elem(Root::Stat(_), _) | Self::Range(Root::Stat(_), _, _)
        )
    }
    pub fn root(&self) -> &str {
        match self {
            Place::Loc(x) | Place::Field(x, _) => x,
            Place::Stat(x) => x,
            Place::Elem(r, _) | Place::Range(r, _, _) => r.name(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Nat(u64),
    /// Width, signedness, canonical decimal mathematical value.
    Integer(u32, bool, String),
    FnAddr(String),
    Bool(bool),
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Arg {
    Val(Operand),
    Shr(Place),
    Mut(Place),
}

/// A permission argument: a variable of the logical context.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LArg {
    Own(String),
    Shr(String),
    Mut(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RVal {
    Use(Operand),
    Prim(String, Operand, Operand),
    /// function, arguments, permission arguments, names for the permissions given
    Call(String, Vec<Arg>, Vec<LArg>, Vec<String>),
    Struct(String, Vec<(String, Operand)>),
    Enum(String, String, Vec<Operand>),
    Array(Vec<Operand>),
    Len(Place),
    CallPtr(Operand, Vec<Arg>),
    /// read through a reference; the second name is the lifetime's token
    Deref(String, String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    pub variant: String,
    pub binds: Vec<String>,
    pub body: Stmt,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stmt {
    Skip,
    Block(Vec<Stmt>),
    Var(String, Ty),
    Assign(Place, RVal),
    Step(String, Vec<LArg>, Vec<String>),
    Take(String, Place),
    Put(Place, String),
    Unpack(String),
    Destruct(String),
    Pack(String),
    Ite(Operand, Box<Stmt>, Box<Stmt>),
    CaseE(Operand, Vec<Arm>),
    Loop(String, Box<Stmt>),
    Brk(String),
    Cont(String),
    Ret(Operand, Vec<String>),
    Abort,
    End(String),
    Prove(Term),
    Assert(Operand),
    /// reference, lent local, token, exclusive
    Lend(String, String, String, bool),
    Unlend(String, String),
    Store(String, Operand, String),
    Let(String, Term),
    Hold(String, Mode, Place),
    HoldCall(String, String, Vec<Arg>, Vec<LArg>, Vec<String>),
    Release(String),
    Enter(String, String, String, Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub fields: Vec<(String, Ty)>,
    pub copy: bool,
    pub plain: bool,
    #[serde(default)]
    pub linear: bool,
    #[serde(default)]
    pub invariants: Vec<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub variants: Vec<(String, Vec<Ty>)>,
    pub copy: bool,
    pub plain: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub mode: Mode,
    pub ty: Ty,
}

/// Source visibility is resolved before core: private/module/package externs
/// become C; only unrestricted pub extern becomes Export.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Linkage {
    #[default]
    Internal,
    C,
    Export(String),
}
impl Linkage {
    pub fn is_internal(&self) -> bool {
        matches!(self, Self::Internal)
    }
}

/// A function. `body: None` is a trusted primitive.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub params: Vec<Param>,
    pub lparams: Vec<String>,
    pub needs: Vec<Param>,
    pub needs_p: Vec<Term>,
    pub ret: Ty,
    pub gives: Vec<(String, Ty)>,
    pub gives_p: Vec<Term>,
    pub body: Option<Stmt>,
    #[serde(default)]
    pub lresults: Vec<String>,
    #[serde(default)]
    pub ret_mode: Mode,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticDecl {
    pub name: String,
    pub ty: Ty,
    pub init: Term,
    #[serde(default, rename = "mut")]
    pub is_mut: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    /// Assumptions of source checking; omitted only by target-independent core fixtures.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<proverb_target::Target>,
    /// Published aliases with already-resolved target types.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_exports: Vec<(String, Ty)>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    /// permission type names, with whether each is linear
    pub perms: Vec<(String, bool)>,
    pub fns: Vec<FnDecl>,
    #[serde(default)]
    pub scopes: Vec<(String, String)>,
    #[serde(default)]
    pub statics: Vec<StaticDecl>,
}

impl Program {
    pub fn static_(&self, name: &str) -> Option<&StaticDecl> {
        self.statics.iter().find(|s| s.name == name)
    }
    pub fn is_enter(&self, name: &str) -> bool {
        self.scopes.iter().any(|(e, _)| e == name)
    }
    pub fn is_exit(&self, name: &str) -> bool {
        self.scopes.iter().any(|(_, e)| e == name)
    }
    pub fn fn_(&self, name: &str) -> Option<&FnDecl> {
        self.fns.iter().find(|f| f.name == name)
    }
    pub fn struct_(&self, name: &str) -> Option<&StructDecl> {
        self.structs.iter().find(|d| d.name == name)
    }
    pub fn enum_(&self, name: &str) -> Option<&EnumDecl> {
        self.enums.iter().find(|d| d.name == name)
    }
}

mod decimal_nat {
    use num_bigint::BigUint;
    use serde::{Deserialize, Deserializer, Serializer, de::Error};
    pub fn serialize<S: Serializer>(n: &BigUint, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&n.to_str_radix(10))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<BigUint, D::Error> {
        let s = String::deserialize(d)?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(D::Error::custom("a logical natural must be decimal digits"));
        }
        s.parse().map_err(D::Error::custom)
    }
}
