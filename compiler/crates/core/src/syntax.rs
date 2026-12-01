//! The core calculus (chapter 13 of the specification), as data.
//!
//! This is the fragment the Lean model covers, constructor for constructor.
//! The serialized form is described in `SCHEMA.md`.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Mode {
    Val,
    Shr,
    Mut,
}

/// A logical term.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Nat(u64),
    Bool(bool),
    Const(String),
    App(Box<Term>, Box<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    Int(u32),
    Bool,
    Unit,
    Ptr(Box<Ty>),
    Named(String),
    /// A permission type `K(index)`.
    Perm(String, Term),
    /// `Ref<k, T>`, or with `true`, `RefMut<k, T>`.
    Ref(Term, bool, Box<Ty>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Place {
    Loc(String),
    Field(String, String),
}

impl Place {
    pub fn root(&self) -> &str {
        match self {
            Place::Loc(x) | Place::Field(x, _) => x,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Nat(u64),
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Linkage::is_internal")]
    pub linkage: Linkage,
    pub fields: Vec<(String, Ty)>,
    pub copy: bool,
    pub plain: bool,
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    /// Published aliases with already-resolved target types.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_exports: Vec<(String, Ty)>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    /// permission type names, with whether each is linear
    pub perms: Vec<(String, bool)>,
    pub fns: Vec<FnDecl>,
}

impl Program {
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
