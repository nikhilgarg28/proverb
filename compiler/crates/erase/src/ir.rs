pub use proverb_core::Linkage;
use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct TypeId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Type {
    U32,
    Bool,
    Unit,
    Pointer(TypeId),
    Struct(usize),
    Enum(usize),
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Field {
    pub name: String,
    pub ty: TypeId,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Struct {
    pub name: String,
    pub linkage: proverb_core::Linkage,
    pub copy: bool,
    pub discard: bool,
    /// The backend must not qualify a layout by silently losing logical fields.
    pub has_erased_fields: bool,
    pub fields: Vec<Field>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Variant {
    pub name: String,
    pub fields: Vec<TypeId>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Enum {
    pub name: String,
    pub linkage: proverb_core::Linkage,
    pub variants: Vec<Variant>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct LocalId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Local {
    pub name: String,
    pub ty: TypeId,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Mode {
    Value,
    Shared,
    Mutable,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Param {
    pub local: LocalId,
    pub mode: Mode,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Function {
    pub name: String,
    pub linkage: proverb_core::Linkage,
    pub params: Vec<Param>,
    pub result: TypeId,
    pub locals: Vec<Local>,
    pub body: Option<StmtId>,
    pub statements: Vec<Stmt>,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Program {
    pub type_exports: Vec<(String, Option<TypeId>)>,
    pub types: Vec<Type>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub functions: Vec<Function>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Place {
    Local(LocalId),
    Field(LocalId, usize),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Operand {
    Read(Place),
    U32(u32),
    Bool(bool),
    Unit,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Arg {
    Value(Operand),
    Shared(Place),
    Mutable(Place),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Lt,
    Ne,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Value {
    Use(Operand),
    Prim(Op, Operand, Operand),
    Call(usize, Vec<Arg>),
    Struct(usize, Vec<Operand>),
    Enum(usize, usize, Vec<Operand>),
    Address(Place),
    Load(LocalId),
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Arm {
    pub variant: usize,
    pub binds: Vec<LocalId>,
    pub body: StmtId,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct StmtId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Stmt {
    Block(Vec<StmtId>),
    Assign(Place, Value),
    If(Operand, StmtId, StmtId),
    Case(Operand, Vec<Arm>),
    Loop(usize, StmtId),
    Break(usize),
    Continue(usize),
    Return(Operand),
    Abort,
    End(LocalId),
    Assert(Operand),
    Store(LocalId, Operand),
}
