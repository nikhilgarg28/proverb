pub use proverb_core::{IntegerValue, Linkage};
use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct TypeId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub enum Type {
    U32,
    Integer { bits: u32, signed: bool },
    Bool,
    Char,
    Float(u32),
    Unit,
    Pointer(TypeId),
    Struct(usize),
    Array(TypeId, u64),
    Slice(TypeId),
    FnPtr(Vec<(Mode, TypeId)>, TypeId),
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
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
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
    pub target: Option<proverb_target::Target>,
    pub statics: Vec<Static>,
    pub type_exports: Vec<(String, Option<TypeId>)>,
    pub types: Vec<Type>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub functions: Vec<Function>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Place {
    Static(usize),
    StaticElement(usize, Index),
    Local(LocalId),
    Field(LocalId, usize),
    Deref(LocalId),
    DerefField(LocalId, usize),
    Element(LocalId, Index),
    DerefElement(LocalId, Index),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Operand {
    Function(usize),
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
    Mod,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Lt,
    Ne,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Value {
    Use(Operand),
    Prim(Op, Operand, Operand),
    CharConversion(Operand),
    FloatBitConversion(Operand),
    Call(usize, Vec<Arg>),
    Struct(usize, Vec<Operand>),
    Enum(usize, usize, Vec<Operand>),
    Address(Place),
    Load(LocalId),
    /// Internal layout adapter: object pointers only, never function pointers.
    /// Erasure introduces this after the original generic body was checked.
    PointerCast(Operand, TypeId),
    Array(Vec<Operand>),
    ArrayRepeat(Operand),
    Range(Place, Index, Index),
    Len(Place, u32),
    CallPtr(Operand, Vec<Arg>),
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
    Unreachable,
    Abort,
    End(LocalId),
    Assert(Operand),
    Store(LocalId, Operand),
}

impl Function {
    /// Renumber runtime function references in a projection of this body.
    /// Local variables, types, statics and control-flow locations keep their IDs.
    pub fn remap_functions(&mut self, map: impl Fn(usize) -> usize) {
        let operand = |operand: &mut Operand| {
            if let Operand::Function(id) = operand {
                *id = map(*id);
            }
        };
        let args = |args: &mut [Arg]| {
            for arg in args {
                if let Arg::Value(value) = arg {
                    operand(value);
                }
            }
        };
        for stmt in &mut self.statements {
            match stmt {
                Stmt::Assign(_, value) => match value {
                    Value::Call(id, arguments) => {
                        *id = map(*id);
                        args(arguments);
                    }
                    Value::CallPtr(pointer, arguments) => {
                        operand(pointer);
                        args(arguments);
                    }
                    Value::Use(o)
                    | Value::CharConversion(o)
                    | Value::FloatBitConversion(o)
                    | Value::PointerCast(o, _)
                    | Value::ArrayRepeat(o) => operand(o),
                    Value::Array(os) | Value::Struct(_, os) | Value::Enum(_, _, os) => {
                        os.iter_mut().for_each(operand);
                    }
                    Value::Prim(_, a, b) => {
                        operand(a);
                        operand(b);
                    }
                    Value::Address(_) | Value::Range(..) | Value::Len(..) | Value::Load(_) => {}
                },
                Stmt::Return(o)
                | Stmt::Store(_, o)
                | Stmt::Assert(o)
                | Stmt::If(o, ..)
                | Stmt::Case(o, _) => operand(o),
                Stmt::CasePlace(..)
                | Stmt::CaseMove(..)
                | Stmt::CaseShared(..)
                | Stmt::Block(_)
                | Stmt::Unreachable
                | Stmt::Loop(..)
                | Stmt::Break(_)
                | Stmt::Continue(_)
                | Stmt::Abort
                | Stmt::End(_) => {}
            }
        }
    }
}

impl Program {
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
                _ => false,
            }
        }
        visit(self, ty, &mut Vec::new())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Index {
    Local(LocalId),
    Deref(LocalId),
    Literal(u64),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Static {
    pub name: String,
    pub ty: TypeId,
    pub init: Vec<Operand>,
}
