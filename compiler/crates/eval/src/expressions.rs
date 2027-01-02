//! Compile-time helpers with expression inputs and expression output.
//! The source checker authorizes each quote and checks its indexed holes.
//! The interpreter only sees opaque handles. Neither source trees nor
//! the caller's bindings enter a run.

use super::{Budget, Host, Prepared, Run, Stop, Val, stuck};
use proverb_erase::{Mode, Program, Type};
use std::sync::Arc;

/// The eraser's function index of a synthetic, bodyless quote constructor,
/// paired with its slot in the checker's table of typed templates.
#[derive(Clone, Copy, Debug)]
pub struct Quote {
    pub function: usize,
    pub template: u32,
    pub holes: usize,
}

/// Only the checked source adapter may register a resolved operation.
/// For `get` supply the actual variant indices of the specialized Option.
#[derive(Clone, Copy, Debug)]
pub enum ArrayOp {
    Len,
    Blank,
    Append,
    IsEmpty,
    Rev,
    /// Private cursor step for `for`. Dropping the first element of
    /// an empty cursor leaves it empty.
    Tail,
    Index,
    Get {
        some: u32,
        none: u32,
    },
}

/// Keep the number of Unicode scalar values beside the UTF-8 text.
/// Copying a name shares storage, concatenation must pay before copying.
#[derive(Debug, PartialEq, Eq)]
pub struct Name {
    text: String,
    characters: u64,
}

impl Name {
    pub fn literal(text: String) -> Arc<Self> {
        Arc::new(Self {
            characters: text.chars().count() as u64,
            text,
        })
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }
}

/// Compiler-supplied constructor metadata. The only values available
/// to this reader are immutable operands of the current evaluation.
pub trait RecordViews: Send + Sync {
    fn discardable(&self, template: u32) -> bool;
    fn fixed_cost(&self, template: u32) -> u64;
    fn describe(
        &self,
        inputs: u32,
        graph: &[Application],
        record: u32,
        budget: u64,
        fields: bool,
    ) -> Option<(Arc<Name>, Vec<Arc<Name>>)>;
}

#[derive(Clone)]
pub enum NameOp {
    RecordFields(bool, Arc<dyn RecordViews>),
    RecordName(Arc<dyn RecordViews>),
    Literal(Arc<Name>),
    ByteLen,
    Concat,
    Equal,
    NotEqual,
    ErrorAt,
    Source,
    Subject,
    FunctionParameters,
    ParameterMode,
    ModeEqual(bool),
    AsStruct,
    AsEnum,
    Parameters,
    ParameterName,
    Field,
    HasAttribute(u32),
    GetAttribute(u32),
    Variable,
    BindVariant,
    Payloads,
}

impl NameOp {
    fn valid(&self, program: &Program, f: &proverb_erase::Function) -> bool {
        let Some(result) = program.types.get(f.result.0) else {
            return false;
        };
        if matches!(self, Self::ParameterMode | Self::ModeEqual(_)) {
            let arg = |i: usize| {
                program
                    .types
                    .get(f.locals.get(f.params.get(i)?.local.0)?.ty.0)
            };
            let mode = |ty: &Type| matches!(ty,Type::Enum(id) if program.enums.get(*id).is_some_and(|e| !e.untagged && e.variants.len()==3 && e.variants.iter().all(|v| v.fields.is_empty() && matches!(v.name.as_str(),"Value"|"Ref"|"RefMut"))));
            return if matches!(self, Self::ParameterMode) {
                f.params.len() == 1 && arg(0).is_some_and(opaque) && mode(result)
            } else {
                f.params.len() == 2
                    && arg(0).is_some_and(mode)
                    && arg(1).is_some_and(mode)
                    && matches!(result, Type::Bool)
            };
        }
        if matches!(self, Self::ByteLen) {
            return natural(result)
                && matches!(f.params.as_slice(), [x] if f.locals.get(x.local.0)
                    .and_then(|l| program.types.get(l.ty.0)).is_some_and(opaque));
        }
        if matches!(self, Self::Literal(_)) {
            return f.params.is_empty() && opaque(result);
        }
        if matches!(self, Self::AsStruct | Self::AsEnum) {
            let Some((_, _, Type::Struct(payload))) = optional_record_layout(program, result)
            else {
                return false;
            };
            return matches!(f.params.as_slice(), [x] if f.locals.get(x.local.0)
                .and_then(|l| program.types.get(l.ty.0))
                .is_some_and(|t| matches!(t, Type::Struct(i) if i == payload)));
        }
        if matches!(self, Self::GetAttribute(_)) {
            return optional_record_layout(program, result).is_some()
                && matches!(f.params.as_slice(), [x] if f.locals.get(x.local.0)
                    .and_then(|l| program.types.get(l.ty.0)).is_some_and(opaque));
        }
        if matches!(self, Self::HasAttribute(_)) {
            return matches!(result, Type::Bool)
                && matches!(f.params.as_slice(), [x] if f.locals.get(x.local.0)
                    .and_then(|l| program.types.get(l.ty.0)).is_some_and(opaque));
        }
        if matches!(
            self,
            Self::FunctionParameters
                | Self::Source
                | Self::Subject
                | Self::RecordFields(..)
                | Self::RecordName(_)
                | Self::Parameters
                | Self::ParameterName
                | Self::Field
                | Self::Variable
                | Self::BindVariant
                | Self::Payloads
        ) {
            return opaque(result)
                && matches!(f.params.as_slice(), [x] if f.locals.get(x.local.0)
                .and_then(|l| program.types.get(l.ty.0)).is_some_and(opaque));
        }
        let [x, y] = f.params.as_slice() else {
            return false;
        };
        let (Some(a), Some(b)) = (f.locals.get(x.local.0), f.locals.get(y.local.0)) else {
            return false;
        };
        if matches!(self, Self::ErrorAt) {
            return opaque(result)
                && [a.ty, b.ty]
                    .iter()
                    .all(|ty| program.types.get(ty.0).is_some_and(opaque));
        }
        a.ty == b.ty
            && program.types.get(a.ty.0).is_some_and(opaque)
            && match self {
                Self::Concat => a.ty == f.result,
                Self::Equal | Self::NotEqual => matches!(result, Type::Bool),
                Self::Literal(_)
                | Self::ByteLen
                | Self::ErrorAt
                | Self::ParameterMode
                | Self::FunctionParameters
                | Self::ModeEqual(_)
                | Self::Source
                | Self::AsStruct
                | Self::AsEnum
                | Self::Subject
                | Self::RecordFields(..)
                | Self::RecordName(_)
                | Self::Parameters
                | Self::ParameterName
                | Self::Field
                | Self::GetAttribute(_)
                | Self::HasAttribute(_)
                | Self::BindVariant
                | Self::Payloads
                | Self::Variable => false,
            }
    }

    fn apply(&self, values: &[Val]) -> Result<Val, String> {
        match (self, values) {
            (Self::ModeEqual(eq), [Val::Enum(a, _), Val::Enum(b, _)]) => {
                Ok(Val::Bool((a == b) == *eq))
            }
            (Self::Literal(name), []) => Ok(Val::Name(name.clone())),
            (Self::ByteLen, [Val::Name(text)]) => Ok(Val::Int(text.as_str().len() as u128)),
            (Self::ErrorAt, [Val::Made { index, .. }, Val::Name(message)]) => Ok(Val::Diagnostic {
                argument: *index,
                message: message.clone(),
            }),
            (Self::Concat, [Val::Name(a), Val::Name(b)]) => {
                let len = a
                    .text
                    .len()
                    .checked_add(b.text.len())
                    .ok_or("too much name text")?;
                let mut text = String::new();
                text.try_reserve_exact(len)
                    .map_err(|_| "too much name text")?;
                text.push_str(&a.text);
                text.push_str(&b.text);
                Ok(Val::Name(Arc::new(Name {
                    text,
                    characters: a.characters.saturating_add(b.characters),
                })))
            }
            (Self::Equal | Self::NotEqual, [Val::Name(a), Val::Name(b)]) => {
                Ok(Val::Bool((a.text == b.text) == matches!(self, Self::Equal)))
            }
            _ => Err("expected compile-time name operands".into()),
        }
    }
}

#[derive(Clone)]
enum Supplied {
    Name(NameOp),
    Quote(u32),
    // Scalar get carries the checked payload type of Option::Some.
    Array(ArrayOp, Option<usize>),
}

fn natural(ty: &Type) -> bool {
    matches!(
        ty,
        Type::U32
            | Type::Integer {
                bits: 32 | 64,
                signed: false
            }
    )
}

fn array_element(ty: &Type) -> bool {
    opaque(ty)
        || matches!(
            ty,
            Type::Bool | Type::Char | Type::U32 | Type::Integer { .. }
        )
}

impl ArrayOp {
    fn valid(self, program: &Program, f: &proverb_erase::Function) -> bool {
        let arg = |n| {
            let param: &proverb_erase::Param = f.params.get(n)?;
            let local = f.locals.get(param.local.0)?;
            program.types.get(local.ty.0)
        };
        let Some(result) = program.types.get(f.result.0) else {
            return false;
        };
        if !arg(0).is_some_and(opaque) {
            return false;
        }
        match self {
            Self::Len => f.params.len() == 1 && natural(result),
            Self::Append => {
                f.params.len() == 2
                    && f.locals[f.params[0].local.0].ty == f.result
                    && arg(1).is_some_and(array_element)
            }
            Self::Blank | Self::Rev | Self::Tail => {
                f.params.len() == 1 && f.locals[f.params[0].local.0].ty == f.result
            }
            Self::IsEmpty => f.params.len() == 1 && matches!(result, Type::Bool),
            Self::Index => {
                f.params.len() == 2 && arg(1).is_some_and(natural) && array_element(result)
            }
            Self::Get { some, none } => {
                let Type::Enum(index) = result else {
                    return false;
                };
                let Some(e) = program.enums.get(*index) else {
                    return false;
                };
                let variants = &e.variants;
                !e.untagged
                    && variants.len() == 2
                    && some != none
                    && variants
                        .get(none as usize)
                        .is_some_and(|v| v.fields.is_empty())
                    && variants.get(some as usize).is_some_and(|v| {
                        matches!(v.fields.as_slice(),
                        [ty] if program.types.get(ty.0).is_some_and(array_element))
                    })
                    && f.params.len() == 2
                    && arg(1).is_some_and(natural)
            }
        }
    }

    /// Called once at registration, after validation of the variant layout.
    fn payload(self, program: &Program, f: &proverb_erase::Function) -> Option<usize> {
        if matches!(self, Self::Index) {
            return (!opaque(&program.types[f.result.0])).then_some(f.result.0);
        }
        if matches!(self, Self::Append) {
            let ty = f.locals[f.params[1].local.0].ty.0;
            return (!opaque(&program.types[ty])).then_some(ty);
        }
        let Self::Get { some, .. } = self else {
            return None;
        };
        let Type::Enum(index) = &program.types[f.result.0] else {
            return None;
        };
        let ty = program.enums[*index].variants[some as usize].fields[0].0;
        (!opaque(&program.types[ty])).then_some(ty)
    }

    #[cfg(test)]
    fn call(self, args: &[Val]) -> Result<Val, String> {
        self.apply(args, &[], None)
    }

    fn apply(
        self,
        args: &[Val],
        values: &[(usize, Scalar)],
        payload: Option<&Type>,
    ) -> Result<Val, String> {
        // Use the same checked retrieval for both forms. These tags are
        // internal to this operation and never escape into the guest.
        if matches!(self, Self::Index) {
            let get = Self::Get { some: 0, none: 1 };
            return match get.apply(args, values, payload)? {
                Val::Enum(0, mut xs) if xs.len() == 1 => Ok(xs.remove(0)),
                _ => Err("compile-time array index out of bounds".into()),
            };
        }
        // Input packs are ranges. A computed sequence stores the exact
        // values, including original input identities across sparse reads.
        if let Some((Val::Array(xs), rest)) = args.split_first() {
            let checked = |x: &Val| match (payload, x) {
                (None, Val::Made { .. }) => Ok(x.clone()),
                (Some(ty), _) if Scalar::output(x.clone(), ty).is_some() => Ok(x.clone()),
                _ => Err("invalid computed array element".to_owned()),
            };
            return Ok(match (self, rest) {
                (Self::Blank, []) => Val::Array(vec![]),
                (Self::Append, [x]) => {
                    if xs.len() >= u32::MAX as usize {
                        return Err("array length overflow".into());
                    }
                    let mut next = xs.clone();
                    next.push(checked(x)?);
                    Val::Array(next)
                }
                (Self::Len, []) => Val::Int(xs.len() as u128),
                (Self::IsEmpty, []) => Val::Bool(xs.is_empty()),
                (Self::Rev, []) => Val::Array(xs.iter().rev().cloned().collect()),
                (Self::Tail, []) => Val::Array(xs.iter().skip(1).cloned().collect()),
                (Self::Get { some, none }, [Val::Int(i)]) => {
                    match usize::try_from(*i).ok().and_then(|i| xs.get(i)) {
                        Some(x) => Val::Enum(some, vec![checked(x)?]),
                        None => Val::Enum(none, vec![]),
                    }
                }
                _ => return Err("invalid compile-time array operation".into()),
            });
        }
        let Some((
            Val::Pack {
                first,
                len,
                reversed,
            },
            rest,
        )) = args.split_first()
        else {
            return Err("expected a pack of expression inputs".into());
        };
        Ok(match (self, rest) {
            (Self::Blank, []) => Val::Array(vec![]),
            (Self::Len, []) => Val::Int(u128::from(*len)),
            // The budget still accounts for all logical elements.
            (Self::Rev, []) => Val::Pack {
                first: *first,
                len: *len,
                reversed: !*reversed,
            },
            (Self::Tail, []) => Val::Pack {
                first: if *len != 0 && !reversed {
                    first.checked_add(1).ok_or("array cursor overflow")?
                } else {
                    *first
                },
                len: len.saturating_sub(1),
                reversed: *reversed,
            },
            (Self::IsEmpty, []) => Val::Bool(*len == 0),
            (Self::Get { some, none }, [Val::Int(i)]) => {
                if *i < u128::from(*len) {
                    let offset = if *reversed {
                        *len - 1 - *i as u32
                    } else {
                        *i as u32
                    };
                    let index = first
                        .checked_add(offset)
                        .ok_or("expression index overflow")?;
                    let element = if let Some(ty) = payload {
                        // A cursor may have advanced beyond the original
                        // start of the pack. Constants stay in source order.
                        values
                            .first()
                            .and_then(|(start, _)| (index as usize).checked_sub(*start))
                            .and_then(|slot| values.get(slot))
                            .filter(|(position, _)| *position == index as usize)
                            .and_then(|(_, value)| value.input(ty))
                            .ok_or("missing or mistyped constant array element")?
                    } else if values.is_empty() {
                        Val::Made { index, scalars: 1 }
                    } else {
                        return Err("constant array cannot supply expression handles".into());
                    };
                    Val::Enum(some, vec![element])
                } else {
                    Val::Enum(none, vec![])
                }
            }
            _ => return Err("invalid compile-time array operation".into()),
        })
    }
}

/// Scalar data crosses the boundary in its erased representation. Guest
/// pointers, code handles and runtime argument trees cannot be supplied.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar {
    Bool(bool),
    Int(u128),
    Char(char),
}

impl Scalar {
    fn input(self, ty: &Type) -> Option<Val> {
        match (self, ty) {
            (Self::Bool(b), Type::Bool) => Some(Val::Bool(b)),
            (Self::Char(c), Type::Char) => Some(Val::Char(c as u32)),
            (Self::Int(v), Type::U32) if v <= u32::MAX as u128 => Some(Val::Int(v)),
            (Self::Int(v), Type::Integer { bits, signed })
                if (1..=128).contains(bits) && super::prim::form(*bits, *signed, v) == v =>
            {
                Some(Val::Int(v))
            }
            _ => None,
        }
    }

    fn output(value: Val, ty: &Type) -> Option<Self> {
        let s = match value {
            Val::Bool(v) => Self::Bool(v),
            Val::Int(v) => Self::Int(v),
            Val::Char(c) => Self::Char(char::from_u32(c)?),
            _ => return None,
        };
        s.input(ty).map(|_| s)
    }
}

fn opaque(ty: &Type) -> bool {
    matches!(ty, Type::Struct(_) | Type::Unit)
}

/// A run records evaluated quotes and the literal values placed in
/// them. Each operand names an earlier result or an input position.
#[derive(Debug, PartialEq, Eq)]
pub enum Application {
    RecordView {
        record: u32,
        len: u32,
        name: Arc<Name>,
    },
    RecordField {
        view: u32,
        ordinal: u32,
        name: Arc<Name>,
    },
    /// The position in the expansion identifies a fresh binding.
    /// Spelling is shared by copies and used only for display.
    Variable(Arc<Name>),
    /// One fresh handle followed by the handles of its payload fields.
    Binding {
        variant: u32,
        arity: u32,
    },
    Payload {
        binding: u32,
        field: u32,
    },
    /// A selection of input handles. Placement validates the range
    /// against the supplied view before looking up any declaration.
    Range {
        first: u32,
        len: u32,
        reversed: bool,
    },
    /// A value at an expression hole, distinct from a binding identity.
    Text(Arc<Name>),
    Quote {
        template: u32,
        splices: Box<[u32]>,
    },
    Literal(Scalar),
    /// The type of a hole determines the constructor, field names and
    /// element types. The guest can only supply a tag and earlier values.
    Aggregate {
        tag: Option<u32>,
        fields: Box<[u32]>,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Expansion {
    pub inputs: u32,
    /// The first result has index `inputs`. Dead results are never placed.
    pub applications: Vec<Application>,
    pub result: u32,
}

/// Immutable between uses. The caller can retain an expansion by observable
/// inputs within a package. Only the caller knows the read dependencies.
pub struct Expressions {
    program: Program,
    supplied: Vec<Option<Supplied>>,
}

/// One checked root. Sharing a program does not grant access to another
/// root's callees or its supplied operations.
pub struct Entry<'a> {
    program: &'a Program,
    prepared: Prepared<'a>,
    entry: usize,
    inputs: u32,
    supplied: &'a [Option<Supplied>],
    result: Option<(u32, u32)>,
}

impl Expressions {
    /// Requires a checked, specialized program. Neither signature shape
    /// nor a function's name can establish its authority to make code.
    pub fn new(p: Program, supplied: &[Quote]) -> Run<Self> {
        Self::with_arrays(p, supplied, &[])
    }

    pub fn with_arrays(p: Program, supplied: &[Quote], arrays: &[(usize, ArrayOp)]) -> Run<Self> {
        Self::with_ops(p, supplied, arrays, &[])
    }

    pub fn with_ops(
        p: Program,
        supplied: &[Quote],
        arrays: &[(usize, ArrayOp)],
        names: &[(usize, NameOp)],
    ) -> Run<Self> {
        let mut operations = vec![None; p.functions.len()];
        for (function, op) in names {
            let Some(f) = p.functions.get(*function) else {
                return stuck("missing name operation");
            };
            if f.body.is_some()
                || !f.linkage.is_internal()
                || f.params.iter().any(|p| p.mode != Mode::Value)
                || !op.valid(&p, f)
                || operations[*function]
                    .replace(Supplied::Name(op.clone()))
                    .is_some()
            {
                return stuck("invalid name operation");
            }
        }
        for &Quote {
            function,
            template,
            holes,
        } in supplied
        {
            let Some(f) = p.functions.get(function) else {
                return stuck("missing quote constructor");
            };
            if f.body.is_some()
                || !f.linkage.is_internal()
                || f.params.len() != holes
                || f.params.iter().any(|p| p.mode != Mode::Value)
                || operations[function]
                    .replace(Supplied::Quote(template))
                    .is_some()
            {
                return stuck("invalid quote constructor");
            }
        }
        for &(function, op) in arrays {
            let Some(f) = p.functions.get(function) else {
                return stuck("missing compile-time array operation");
            };
            if f.body.is_some()
                || !f.linkage.is_internal()
                || f.params.iter().any(|p| p.mode != Mode::Value)
                || !op.valid(&p, f)
                || operations[function]
                    .replace(Supplied::Array(op, op.payload(&p, f)))
                    .is_some()
            {
                return stuck("invalid compile-time array operation");
            }
        }
        Ok(Self {
            program: p,
            supplied: operations,
        })
    }

    /// Do no layout work before the first admitted request. Only the
    /// reachable closure depends on the entry, never on its input values.
    pub fn entry(&self, entry: usize) -> Run<Entry<'_>> {
        let p = &self.program;
        let Some(f) = p.functions.get(entry) else {
            return stuck("missing expression macro");
        };
        if f.body.is_none() || f.params.iter().any(|p| p.mode != Mode::Value) {
            return stuck("expected a macro body with expression inputs");
        }
        let inputs = u32::try_from(f.params.len())
            .map_err(|_| Stop::Stuck("too many expression inputs".into()))?;
        let prepared = Prepared::new(p, entry, |g| self.supplied[g].is_some())?;
        Ok(Entry {
            program: p,
            prepared,
            entry,
            inputs,
            supplied: &self.supplied,
            result: None,
        })
    }
}

#[derive(Clone, Debug)]
pub enum RecordValue {
    Text(Arc<Name>),
    Scalar(Scalar),
    Variant(String, Vec<RecordValue>),
    Record(Vec<(String, RecordValue)>),
    Array(Vec<RecordValue>),
    Repeat(Box<RecordValue>, u64),
}

impl RecordValue {
    fn materialization_steps(&self) -> u64 {
        match self {
            Self::Text(text) => text.as_str().len() as u64,
            Self::Array(xs) | Self::Variant(_, xs) => xs
                .iter()
                .map(|v| v.materialization_steps().saturating_add(1))
                .fold(0, u64::saturating_add),
            Self::Record(fields) => fields
                .iter()
                .map(|(_, v)| v.materialization_steps().saturating_add(1))
                .fold(0, u64::saturating_add),
            Self::Repeat(x, n) => x
                .materialization_steps()
                .saturating_add(1)
                .saturating_mul(*n),
            _ => 0,
        }
    }

    fn input(&self, p: &Program, ty: &Type) -> Option<Val> {
        let Type::Array(elem, len) = ty else {
            return self.atom(p, ty);
        };
        let elem = p.types.get(elem.0)?;
        match self {
            Self::Array(xs) if xs.len() as u64 == *len => Some(Val::Array(
                xs.iter().map(|x| x.atom(p, elem)).collect::<Option<_>>()?,
            )),
            Self::Repeat(_, 0) if *len == 0 => Some(Val::Array(Vec::new())),
            Self::Repeat(x, n) if n == len => Some(Val::Array(vec![
                x.atom(p, elem)?;
                usize::try_from(*n).ok()?
            ])),
            _ => None,
        }
    }

    fn atom(&self, p: &Program, ty: &Type) -> Option<Val> {
        match self {
            Self::Array(_) | Self::Repeat(..) => None,
            Self::Text(text) => {
                let Type::Struct(i) = ty else { return None };
                let layout = p.structs.get(*i)?;
                (layout.fields.is_empty() && !layout.has_erased_fields)
                    .then(|| Val::Name(text.clone()))
            }
            Self::Scalar(s) => s.input(ty),
            Self::Record(values) => {
                let Type::Struct(index) = ty else { return None };
                let layout = p.structs.get(*index)?;
                if layout.has_erased_fields || layout.fields.len() != values.len() {
                    return None;
                }
                let mut parts = Vec::with_capacity(values.len());
                for field in &layout.fields {
                    let i = values
                        .binary_search_by(|(key, _)| key.cmp(&field.name))
                        .ok()?;
                    parts.push(values[i].1.input(p, p.types.get(field.ty.0)?)?);
                }
                Some(Val::Struct(parts))
            }
            Self::Variant(name, fields) => {
                let Type::Enum(index) = ty else { return None };
                let e = p.enums.get(*index)?;
                if e.untagged
                    || (option_layout(p, ty).is_none()
                        && e.variants.iter().any(|v| !v.fields.is_empty()))
                {
                    return None;
                }
                let tag = e.variants.iter().position(|v| &v.name == name)?;
                let layout = &e.variants[tag].fields;
                if fields.len() != layout.len() {
                    return None;
                }
                let payload = fields
                    .iter()
                    .zip(layout)
                    .map(|(v, t)| v.input(p, p.types.get(t.0)?))
                    .collect::<Option<_>>()?;
                Some(Val::Enum(u32::try_from(tag).ok()?, payload))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Attribute {
    pub key: u32,
    pub fields: Option<Vec<Option<RecordValue>>>,
}

fn option_layout<'a>(program: &'a Program, ty: &Type) -> Option<(u32, u32, &'a Type)> {
    let Type::Enum(index) = ty else { return None };
    let e = program.enums.get(*index)?;
    if e.untagged || e.variants.len() != 2 {
        return None;
    }
    let none = e.variants.iter().position(|v| v.fields.is_empty())?;
    let some = 1 - none;
    let [payload] = e.variants[some].fields.as_slice() else {
        return None;
    };
    Some((some as u32, none as u32, program.types.get(payload.0)?))
}

fn optional_record_layout<'a>(program: &'a Program, ty: &Type) -> Option<(u32, u32, &'a Type)> {
    option_layout(program, ty).filter(|(_, _, ty)| matches!(ty, Type::Struct(_)))
}

/// A variadic tail or an immutable view supplied at a fixed input.
#[derive(Clone, Copy)]
pub enum Collected<'a> {
    /// Elements get fresh handles beyond all parameters, including
    /// the receiver, constants and private type arguments.
    Fields {
        parameter: u32,
        choices: Option<u32>,
        len: u32,
        name: Option<&'a Arc<Name>>,
        modes: Option<&'a [&'static str]>,
        arities: Option<&'a [u32]>,
        parameters: &'a [Arc<Name>],
        field_names: Option<&'a [Arc<Name>]>,
        attributes: Option<&'a [Vec<Attribute>]>,
    },
    Expressions(u32),
    Scalars(u32),
}

/// Shape and unit components come from the checked parameter, so
/// distinct positions cannot trade scalars even when nested.
fn tuple(program: &Program, ty: &Type, values: &[Scalar]) -> Option<Val> {
    fn read(
        p: &Program,
        ty: &Type,
        values: &mut std::slice::Iter<'_, Scalar>,
        depth: usize,
    ) -> Option<Val> {
        if depth >= 64 {
            return None;
        }
        match ty {
            Type::Unit => Some(Val::Unit),
            Type::Struct(s) => {
                let data = p.structs.get(*s)?;
                if data.has_erased_fields || !(1..=12).contains(&data.fields.len()) {
                    return None;
                }
                let mut parts = Vec::with_capacity(data.fields.len());
                for (i, f) in data.fields.iter().enumerate() {
                    if f.name.parse::<usize>().ok()? != i {
                        return None;
                    }
                    parts.push(read(p, p.types.get(f.ty.0)?, values, depth + 1)?);
                }
                Some(Val::Struct(parts))
            }
            _ => values.next()?.input(ty),
        }
    }
    if !matches!(ty, Type::Struct(_) | Type::Unit) {
        return None;
    }
    let mut parts = values.iter();
    let value = read(program, ty, &mut parts, 0)?;
    parts.next().is_none().then_some(value)
}

/// Charge materialization before allocating any repeated values.
fn materialization_steps(fields: &[Option<RecordValue>]) -> u64 {
    fields
        .iter()
        .flatten()
        .map(RecordValue::materialization_steps)
        .fold(0, u64::saturating_add)
}

/// The outer Option and record each cost one step, as does each
/// field. A present optional field also copies a payload.
fn attribute_steps(p: &Program, ty: Option<&Type>, parts: &[Option<RecordValue>]) -> u64 {
    let base = 2u64
        .saturating_add(parts.len() as u64)
        .saturating_add(materialization_steps(parts));
    let Some(Type::Struct(index)) = ty else {
        return base;
    };
    let Some(schema) = p.structs.get(*index) else {
        return base;
    };
    let extra = schema
        .fields
        .iter()
        .zip(parts)
        .filter(|(field, v)| {
            v.is_some()
                && p.types
                    .get(field.ty.0)
                    .is_some_and(|ty| option_layout(p, ty).is_some())
        })
        .count();
    base.saturating_add(extra as u64)
}

/// Construct an ordinary checked record in field order. Optional fields
/// use the erased variant numbers, never a guessed Some/None convention.
fn record(program: &Program, ty: &Type, values: &[Option<RecordValue>]) -> Option<Val> {
    let Type::Struct(index) = ty else { return None };
    let schema = program.structs.get(*index)?;
    if schema.has_erased_fields || schema.fields.len() != values.len() {
        return None;
    }
    let mut fields = Vec::with_capacity(values.len());
    for (field, value) in schema.fields.iter().zip(values) {
        let ty = program.types.get(field.ty.0)?;
        if let Some((some, none, payload)) = option_layout(program, ty) {
            fields.push(match value {
                Some(s) => Val::Enum(some, vec![s.input(program, payload)?]),
                None => Val::Enum(none, vec![]),
            });
        } else {
            fields.push(value.as_ref()?.input(program, ty)?);
        }
    }
    Some(Val::Struct(fields))
}

impl Entry<'_> {
    /// Translate only original input handles. Private arguments precede
    /// the fields and nodes created by the guest follow them.
    pub fn field_ordinal(&self, count: u32, handle: u32) -> Option<u32> {
        handle.checked_sub(self.inputs).filter(|i| *i < count)
    }

    /// Only a checked Result with code and Error handles may opt into fallible
    /// expansion. Get both tags from its resolved declaration.
    pub fn returning_result(mut self, ok: u32, err: u32) -> Run<Self> {
        let p = self.program;
        let ty = p.functions[self.entry].result;
        let valid = matches!(p.types.get(ty.0), Some(Type::Enum(i))
            if p.enums.get(*i).is_some_and(|e| !e.untagged && e.variants.len() == 2
                && e.variants.iter().all(|v| matches!(v.fields.as_slice(), [field] if p.types.get(field.0).is_some_and(opaque)))));
        if !valid || !matches!((ok, err), (0, 1) | (1, 0)) {
            return stuck("invalid Result for expression macro");
        }
        self.result = Some((ok, err));
        Ok(self)
    }

    fn output(&self, value: Val, inputs: u32) -> Run<Val> {
        let Some((ok, err)) = self.result else {
            return Ok(value);
        };
        let Val::Enum(tag, mut fields) = value else {
            return stuck("macro did not return a Result");
        };
        if fields.len() == 1 {
            match fields.pop().unwrap() {
                code @ Val::Made { .. } if tag == ok => return Ok(code),
                Val::Diagnostic { argument, message } if tag == err && argument < inputs => {
                    return Err(Stop::Rejected { argument, message });
                }
                _ => {}
            }
        }
        stuck("expected Ok(code) or Err(error at an input)")
    }

    pub fn expand(&self, budget: Budget) -> (Run<Expansion>, Budget) {
        self.expand_with(&[], budget)
    }

    /// Inputs use their original parameter numbers. Only the positions
    /// supplied as constants may be inspected by guest code. In particular,
    /// an Expr<bool> remains opaque even beside a bool.
    pub fn expand_with(
        &self,
        constants: &[(usize, Scalar)],
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        self.expand_args(constants, None, None, budget)
    }

    /// The last guest parameter receives a pack. Its members occupy
    /// separate positions in the placed signature, including zero when
    /// the caller supplied no trailing arguments.
    pub fn expand_variadic(
        &self,
        constants: &[(usize, Scalar)],
        count: u32,
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        self.expand_args(constants, Some(Collected::Expressions(count)), None, budget)
    }

    /// Every collected position must be a scalar. Opt into this
    /// separately so a constant cannot take the place of a code handle.
    pub fn expand_scalars(
        &self,
        constants: &[(usize, Scalar)],
        count: u32,
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        self.expand_args(constants, Some(Collected::Scalars(count)), None, budget)
    }

    /// Values in the options record have no expression handles. Its
    /// single slot follows the expanded pack, even when the pack is empty.
    pub fn expand_args(
        &self,
        constants: &[(usize, Scalar)],
        tail: Option<Collected<'_>>,
        options: Option<&[Option<RecordValue>]>,
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        self.expand_observing(constants, tail, options, &[], budget)
    }

    /// The checked caller supplies exact positional spellings only
    /// for programs that can reach `Expr.source`. A created quote has
    /// no source, including when it only splices one of these inputs.
    pub fn expand_observing(
        &self,
        constants: &[(usize, Scalar)],
        tail: Option<Collected<'_>>,
        options: Option<&[Option<RecordValue>]>,
        spellings: &[Arc<Name>],
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        self.expand_inputs(constants, &[], &[], tail, options, spellings, budget)
    }

    /// Composite constant arguments carry only the scalar leaves.
    #[allow(clippy::too_many_arguments)]
    pub fn expand_inputs(
        &self,
        constants: &[(usize, Scalar)],
        tuples: &[(usize, Box<[Scalar]>)],
        names: &[(usize, Arc<Name>)],
        tail: Option<Collected<'_>>,
        options: Option<&[Option<RecordValue>]>,
        spellings: &[Arc<Name>],
        budget: Budget,
    ) -> (Run<Expansion>, Budget) {
        let mut args: Vec<_> = (0..self.inputs)
            .map(|index| Val::Made { index, scalars: 1 })
            .collect();
        let f = &self.program.functions[self.entry];
        let invalid = |reason| {
            (
                stuck(reason),
                Budget {
                    steps: 0,
                    bytes: 0,
                    depth: 0,
                },
            )
        };
        let input = |i: usize| &self.program.types[f.locals[f.params[i].local.0].ty.0];
        let named = u32::from(options.is_some());
        let Some(positional) = self.inputs.checked_sub(named) else {
            return invalid("missing options parameter");
        };
        let mut remaining = budget;
        if let Some(values) = options {
            let Some(steps) = budget.steps.checked_sub(materialization_steps(values)) else {
                return (
                    Err(Stop::Over(super::Bound::Steps)),
                    Budget {
                        steps: 0,
                        bytes: 0,
                        depth: 0,
                    },
                );
            };
            remaining.steps = steps;
            // Declaration producers take a subject followed by the options
            // record. Their private type arguments follow all written
            // parameters. An expression entry has no such hidden slots.
            let index = match tail {
                Some(Collected::Fields { parameter, .. }) if parameter < positional => {
                    parameter + 1
                }
                Some(Collected::Fields { .. }) => {
                    return invalid("missing declaration options slot");
                }
                _ => positional,
            } as usize;
            let Some(guest) = record(self.program, input(index), values) else {
                return invalid("options do not fit their parameter");
            };
            args[index] = guest;
        }
        let mut subject = None;
        let mut members = None;
        let inputs = if let Some(Collected::Fields {
            parameter,
            choices,
            len,
            name,
            modes,
            arities,
            parameters,
            field_names,
            attributes,
        }) = tail
        {
            if parameter >= positional || !opaque(input(parameter as usize)) {
                return invalid("expected a declaration view parameter");
            }
            // Leave fields at the end of the input range. Placement
            // indexes them relative to the start of computed values.
            // Keep the subject, chosen traits, generic parameters and fields
            // in disjoint handle ranges. A missing list differs from a
            // present but empty parameter.
            let mut generic_start = self.inputs;
            if let Some(count) = choices {
                let index = parameter + 1;
                if index >= positional || options.is_some() || !opaque(input(index as usize)) {
                    return invalid("expected a trait list parameter");
                }
                let Some(end) = generic_start.checked_add(count) else {
                    return invalid("too many trait handles");
                };
                args[index as usize] = Val::Pack {
                    first: generic_start,
                    len: count,
                    reversed: false,
                };
                generic_start = end;
            }
            let Some(first) = u32::try_from(parameters.len())
                .ok()
                .and_then(|n| generic_start.checked_add(n))
            else {
                return invalid("too many generic parameter handles");
            };
            let Some(end) = first.checked_add(len) else {
                return invalid("too many field handles");
            };
            if let Some(names) = field_names {
                if names.len() != len as usize {
                    return invalid("field names do not match the declaration view");
                }
                members = Some(DescriptorNames { first, names });
            }
            if attributes.is_some_and(|rows| rows.len() != len as usize) {
                return invalid("attribute rows must match the declaration");
            }
            if arities.is_some_and(|xs| xs.len() != len as usize) {
                return invalid("variant arities must match the declaration");
            }
            if modes.is_some_and(|xs| xs.len() != len as usize) {
                return invalid("parameter modes must match the declaration");
            }
            subject = Some(SubjectView {
                modes,
                parameters: DescriptorNames {
                    first: generic_start,
                    names: parameters,
                },
                arities,
                attributes,
                parameter,
                first,
                len,
                name,
            });
            args[parameter as usize] = Val::Pack {
                first,
                len,
                reversed: false,
            };
            end
        } else if let Some(Collected::Expressions(len) | Collected::Scalars(len)) = tail {
            let Some(first) = positional.checked_sub(1) else {
                return invalid("missing variadic parameter");
            };
            if !opaque(input(first as usize)) {
                return invalid("expected a compile-time array parameter");
            }
            let Some(end) = first.checked_add(len).and_then(|n| n.checked_add(named)) else {
                return invalid("too many variadic arguments");
            };
            args[first as usize] = Val::Pack {
                first,
                len,
                reversed: false,
            };
            end
        } else {
            self.inputs
        };
        // A scalar tail already lives in the input key, in source order.
        // Borrow it for the run. A pack still costs its logical length
        // and reversing a pack never copies a caller's values.
        let (constants, collected) = if let Some(Collected::Scalars(len)) = tail {
            let first = (positional - 1) as usize;
            let at = constants
                .iter()
                .position(|&(i, _)| i >= first)
                .unwrap_or(constants.len());
            let (fixed, tail) = constants.split_at(at);
            if tail.len() != len as usize
                || tail
                    .iter()
                    .enumerate()
                    .any(|(i, &(pos, _))| pos != i + first)
            {
                return invalid("expected contiguous constant array elements");
            }
            (fixed, tail)
        } else {
            (constants, &[][..])
        };
        if !spellings.is_empty() && spellings.len() != (inputs - named) as usize {
            return invalid("expected a spelling for each positional argument");
        }
        let mut host = Builder {
            subject,
            members,
            spellings,
            collected,
            program: self.program,
            supplied: self.supplied,
            applications: vec![],
            next: inputs,
        };
        for &(i, value) in constants {
            let Some(slot @ Val::Made { .. }) = args.get_mut(i) else {
                return invalid("missing or duplicate constant argument");
            };
            let Some(arg) = value.input(input(i)) else {
                return invalid("constant does not fit its parameter");
            };
            *slot = arg;
        }
        for (i, name) in names {
            let Some(slot @ Val::Made { .. }) = args.get_mut(*i) else {
                return invalid("missing or duplicate name argument");
            };
            if !opaque(input(*i)) {
                return invalid("name does not fit its parameter");
            }
            *slot = Val::Name(name.clone());
        }
        for (i, parts) in tuples {
            let Some(slot @ Val::Made { .. }) = args.get_mut(*i) else {
                return invalid("missing or duplicate tuple argument");
            };
            let Some(arg) = tuple(self.program, input(*i), parts) else {
                return invalid("tuple does not fit its parameter");
            };
            *slot = arg;
        }
        for (i, arg) in args.iter().enumerate() {
            if matches!(arg, Val::Made { .. }) && !opaque(input(i)) {
                return invalid("missing constant argument");
            }
        }
        let (result, mut used) = self.prepared.evaluate_here(args, remaining, &mut host);
        used.steps += budget.steps - remaining.steps;
        let expansion = result
            .and_then(|value| self.output(value, inputs))
            .and_then(|value| match value {
                Val::Made { index, .. } if index < host.next => Ok(Expansion {
                    inputs,
                    applications: host.applications,
                    result: index,
                }),
                _ => stuck("macro did not return an expression"),
            });
        (expansion, used)
    }
}

/// A field is an input handle. Earlier handles are ordinary parameters
/// and later handles belong to the application graph. A reversed or
/// sliced view preserves the handle of each field.
struct DescriptorNames<'q> {
    first: u32,
    names: &'q [Arc<Name>],
}

impl DescriptorNames<'_> {
    fn get(&self, handle: u32) -> Option<Arc<Name>> {
        let ordinal = handle.checked_sub(self.first)?;
        self.names.get(ordinal as usize).cloned()
    }
}

struct SubjectView<'q> {
    parameters: DescriptorNames<'q>,
    modes: Option<&'q [&'static str]>,
    arities: Option<&'q [u32]>,
    attributes: Option<&'q [Vec<Attribute>]>,
    parameter: u32,
    first: u32,
    len: u32,
    name: Option<&'q Arc<Name>>,
}

impl SubjectView<'_> {
    fn attribute_row(&self, handle: u32) -> Option<&[Attribute]> {
        self.attributes?
            .get(handle.checked_sub(self.first)? as usize)
            .map(Vec::as_slice)
    }

    fn represents(&self, value: &Val) -> bool {
        matches!(value, Val::Pack { first, len, reversed: false }
            if *first == self.first && *len == self.len)
    }
}

struct Builder<'q> {
    members: Option<DescriptorNames<'q>>,
    /// Only the original declaration view may read this projection.
    subject: Option<SubjectView<'q>>,
    spellings: &'q [Arc<Name>],
    collected: &'q [(usize, Scalar)],
    program: &'q Program,
    supplied: &'q [Option<Supplied>],
    applications: Vec<Application>,
    next: u32,
}

impl Builder<'_> {
    fn application(&self, handle: u32) -> Option<&Application> {
        let inputs = self
            .next
            .checked_sub(u32::try_from(self.applications.len()).ok()?)?;
        self.applications.get(handle.checked_sub(inputs)? as usize)
    }

    fn view_cost(&self, views: &dyn RecordViews, index: u32, scalars: u64) -> u64 {
        match self.application(index) {
            Some(Application::Quote { template, .. }) => {
                scalars.saturating_add(views.fixed_cost(*template))
            }
            _ => 0,
        }
    }

    fn observe(
        &mut self,
        views: &dyn RecordViews,
        args: &[Val],
        fields: bool,
        discard: bool,
    ) -> Result<Val, String> {
        let [Val::Made { index, scalars }] = args else {
            return Err("expected a generated record".into());
        };
        let inputs = self.next - self.applications.len() as u32;
        if discard
            && !matches!(self.application(*index),Some(Application::Quote{template,..}) if views.discardable(*template))
        {
            return Err(
                "the generated record does not satisfy Discard required by the helper".into(),
            );
        }
        let cost = self.view_cost(views, *index, *scalars);
        let (name, labels) = views
            .describe(inputs, &self.applications, *index, cost, fields)
            .ok_or("invalid record view")?;
        if !fields {
            return Ok(Val::Name(name));
        }
        let len = u32::try_from(labels.len()).map_err(|_| "too many generated fields")?;
        let view = self.save(Application::RecordView {
            record: *index,
            len,
            name,
        })?;
        let first = self.next;
        for (ordinal, name) in labels.into_iter().enumerate() {
            self.save(Application::RecordField {
                view,
                ordinal: ordinal as u32,
                name,
            })?;
        }
        Ok(Val::Pack {
            first,
            len,
            reversed: false,
        })
    }

    fn variant(&self, handle: u32) -> Option<(u32, u32)> {
        let view = self.subject.as_ref()?;
        let ordinal = handle.checked_sub(view.first)?;
        Some((ordinal, *view.arities?.get(ordinal as usize)?))
    }

    fn bind_variant(&mut self, handle: u32) -> Result<Val, String> {
        let (variant, arity) = self
            .variant(handle)
            .ok_or("expected a variant of the input declaration")?;
        let binding = self.save(Application::Binding { variant, arity })?;
        for field in 0..arity {
            self.save(Application::Payload { binding, field })?;
        }
        Ok(Val::Made {
            index: binding,
            scalars: 1,
        })
    }

    fn payloads(&self, binding: u32) -> Option<Val> {
        let first = self
            .next
            .checked_sub(self.applications.len().try_into().ok()?)?;
        let Application::Binding { arity, .. } = self
            .applications
            .get(binding.checked_sub(first)? as usize)?
        else {
            return None;
        };
        Some(Val::Pack {
            first: binding.checked_add(1)?,
            len: *arity,
            reversed: false,
        })
    }

    /// Store only values with their checked representation. Handles,
    /// addresses and other guest capabilities cannot hide in an aggregate.
    fn literal(&mut self, value: Val, ty: &Type, depth: u32) -> Result<u32, String> {
        let invalid = "invalid expression splice operand";
        if depth >= 64 {
            return Err("literal nesting budget exhausted".into());
        }
        let p = self.program;
        let mut fields = vec![];
        let tag = match (value, ty) {
            (Val::Struct(vs), Type::Struct(id)) => {
                let data = &p.structs[*id];
                if data.has_erased_fields || vs.len() != data.fields.len() {
                    return Err(invalid.into());
                }
                for (v, field) in vs.into_iter().zip(&data.fields) {
                    fields.push(self.literal(v, &p.types[field.ty.0], depth + 1)?);
                }
                None
            }
            (Val::Enum(tag, vs), Type::Enum(id)) => {
                let data = &p.enums[*id];
                let variant = data.variants.get(tag as usize).ok_or(invalid)?;
                if data.untagged || vs.len() != variant.fields.len() {
                    return Err(invalid.into());
                }
                for (v, ty) in vs.into_iter().zip(&variant.fields) {
                    fields.push(self.literal(v, &p.types[ty.0], depth + 1)?);
                }
                Some(tag)
            }
            (Val::Array(vs), Type::Array(elem, len)) if vs.len() as u64 == *len => {
                for v in vs {
                    fields.push(self.literal(v, &p.types[elem.0], depth + 1)?);
                }
                None
            }
            (Val::Unit, Type::Unit) => None,
            (v, ty) => {
                let scalar = Scalar::output(v, ty).ok_or(invalid)?;
                return self.save(Application::Literal(scalar));
            }
        };
        self.save(Application::Aggregate {
            tag,
            fields: fields.into_boxed_slice(),
        })
    }

    fn save(&mut self, value: Application) -> Result<u32, String> {
        let index = self.next;
        self.next = index.checked_add(1).ok_or("too many quote applications")?;
        self.applications.push(value);
        Ok(index)
    }
}

// Every aggregate node, including an empty record, adds an application.
// A scalar splice is already covered by the call.
fn literal_steps(v: &Val) -> u64 {
    match v {
        Val::Array(fs) | Val::Struct(fs) | Val::Enum(_, fs) => fs
            .iter()
            .map(|f| literal_steps(f).max(1))
            .fold(1u64, u64::saturating_add),
        _ => 0,
    }
}

impl Host for Builder<'_> {
    fn extra_steps(&self, function: usize, args: &[Val]) -> u64 {
        match (self.supplied.get(function), args) {
            (
                Some(Some(Supplied::Name(
                    NameOp::RecordFields(_, views) | NameOp::RecordName(views),
                ))),
                [Val::Made { index, scalars }],
            ) => self.view_cost(views.as_ref(), *index, *scalars),
            (Some(Some(Supplied::Name(NameOp::BindVariant))), [Val::Made { index, .. }]) => self
                .variant(*index)
                .map_or(0, |(_, arity)| u64::from(arity)),
            (Some(Some(Supplied::Quote(_))), args) => {
                args.iter().map(literal_steps).fold(0, u64::saturating_add)
            }
            (
                Some(Some(Supplied::Name(
                    op @ (NameOp::HasAttribute(_) | NameOp::GetAttribute(_)),
                ))),
                [Val::Made { index, .. }],
            ) => {
                let Some(row) = self.subject.as_ref().and_then(|s| s.attribute_row(*index)) else {
                    return 0;
                };
                // Bound repeated scans and the fresh Option, record and
                // payload copied on each successful read.
                let scan = row.len() as u64;
                let NameOp::GetAttribute(key) = op else {
                    return scan;
                };
                let payload = row
                    .iter()
                    .find(|a| a.key == *key)
                    .and_then(|a| a.fields.as_ref())
                    .map_or(1, |parts| {
                        let p = self.program;
                        let record = p
                            .functions
                            .get(function)
                            .and_then(|f| p.types.get(f.result.0))
                            .and_then(|ty| optional_record_layout(p, ty))
                            .map(|(_, _, ty)| ty);
                        attribute_steps(p, record, parts)
                    });
                scan.saturating_add(payload)
            }
            (Some(Some(Supplied::Name(NameOp::Concat))), [Val::Name(a), Val::Name(b)]) => {
                a.characters.saturating_add(b.characters)
            }
            _ => 0,
        }
    }

    fn call(&mut self, function: usize, args: Vec<Val>) -> Option<Result<Val, String>> {
        let template = match self.supplied.get(function)?.as_ref()? {
            Supplied::Name(op @ (NameOp::BindVariant | NameOp::Payloads)) => {
                let [Val::Made { index, .. }] = args.as_slice() else {
                    return Some(Err("expected a variant handle".into()));
                };
                return Some(if matches!(op, NameOp::BindVariant) {
                    self.bind_variant(*index)
                } else {
                    self.payloads(*index)
                        .ok_or_else(|| "expected a variant binding".into())
                });
            }
            Supplied::Name(NameOp::Variable) => {
                let [Val::Name(label)] = args.as_slice() else {
                    return Some(Err("expected a name for a variable".into()));
                };
                // The label stays shared. A handle is a single scalar.
                return Some(
                    self.save(Application::Variable(label.clone()))
                        .map(|index| Val::Made { index, scalars: 1 }),
                );
            }
            Supplied::Name(op @ (NameOp::HasAttribute(key) | NameOp::GetAttribute(key))) => {
                let (Some(view), [Val::Made { index, .. }]) = (&self.subject, args.as_slice())
                else {
                    return Some(Err("expected an attribute view".into()));
                };
                let Some(row) = view.attribute_row(*index) else {
                    return Some(Err("expected a field of the input declaration".into()));
                };
                let attr = row.iter().find(|a| a.key == *key);
                if matches!(op, NameOp::HasAttribute(_)) {
                    return Some(Ok(Val::Bool(attr.is_some())));
                }
                let result = self.program.functions[function].result;
                let Some((some, none, ty)) =
                    optional_record_layout(self.program, &self.program.types[result.0])
                else {
                    return Some(Err("expected an optional attribute record".into()));
                };
                let Some(attr) = attr else {
                    return Some(Ok(Val::Enum(none, vec![])));
                };
                return Some(
                    attr.fields
                        .as_ref()
                        .and_then(|fields| record(self.program, ty, fields))
                        .map(|v| Val::Enum(some, vec![v]))
                        .ok_or_else(|| "expected a scalar attribute record".into()),
                );
            }
            Supplied::Name(NameOp::Parameters) => {
                return Some(match (&self.subject, args.as_slice()) {
                    (Some(subject), [value]) if subject.represents(value) => Ok(Val::Pack {
                        first: subject.parameters.first,
                        len: subject.parameters.names.len() as u32,
                        reversed: false,
                    }),
                    _ => Err("expected a declaration input".into()),
                });
            }
            Supplied::Name(NameOp::ParameterName) => {
                return Some(match args.as_slice() {
                    [Val::Made { index, .. }] => self
                        .subject
                        .as_ref()
                        .and_then(|s| s.parameters.get(*index))
                        .map(Val::Name)
                        .ok_or_else(|| {
                            "expected a generic parameter of the input declaration".into()
                        }),
                    _ => Err("expected a generic parameter handle".into()),
                });
            }
            Supplied::Name(op @ (NameOp::RecordFields(_, views) | NameOp::RecordName(views))) => {
                let views = views.clone();
                let fields = matches!(op, NameOp::RecordFields(..));
                return Some(self.observe(
                    views.as_ref(),
                    &args,
                    fields,
                    matches!(op, NameOp::RecordFields(true, _)),
                ));
            }
            Supplied::Name(NameOp::Field) => {
                return Some(match args.as_slice() {
                    [Val::Made { index, .. }] => self
                        .members
                        .as_ref()
                        .and_then(|m| m.get(*index))
                        .or_else(|| match self.application(*index) {
                            Some(Application::RecordField { name, .. }) => Some(name.clone()),
                            _ => None,
                        })
                        .map(Val::Name)
                        .ok_or_else(|| "expected a field of the input declaration".into()),
                    _ => Err("expected a field handle".into()),
                });
            }
            Supplied::Name(NameOp::ErrorAt)
                if let [value @ Val::Pack { .. }, Val::Name(message)] = args.as_slice() =>
            {
                return Some(match &self.subject {
                    Some(subject) if subject.represents(value) => Ok(Val::Diagnostic {
                        argument: subject.parameter,
                        message: message.clone(),
                    }),
                    _ => Err("expected the input declaration".into()),
                });
            }
            Supplied::Name(op @ (NameOp::AsStruct | NameOp::AsEnum)) => {
                let (Some(view), [value]) = (&self.subject, args.as_slice()) else {
                    return Some(Err("missing declaration view".into()));
                };
                if !view.represents(value) {
                    return Some(Err("expected the input declaration".into()));
                }
                let result = self.program.functions[function].result;
                let Some((some, none, _)) =
                    optional_record_layout(self.program, &self.program.types[result.0])
                else {
                    return Some(Err("expected an optional declaration view".into()));
                };
                return Some(Ok(
                    if view.arities.is_some() == matches!(op, NameOp::AsEnum) {
                        Val::Enum(some, vec![value.clone()])
                    } else {
                        Val::Enum(none, vec![])
                    },
                ));
            }
            Supplied::Name(NameOp::FunctionParameters) => {
                return Some(match (&self.subject, args.as_slice()) {
                    (Some(view), [v]) if view.modes.is_some() && view.represents(v) => {
                        Ok(v.clone())
                    }
                    _ => Err("expected the input function".into()),
                });
            }
            Supplied::Name(NameOp::ParameterMode) => {
                let mode = (|| {
                    let [Val::Made { index, .. }] = args.as_slice() else {
                        return None;
                    };
                    let view = self.subject.as_ref()?;
                    let name = *view.modes?.get(index.checked_sub(view.first)? as usize)?;
                    let result = self.program.functions[function].result;
                    let Type::Enum(id) = self.program.types[result.0] else {
                        return None;
                    };
                    let tag = self.program.enums[id]
                        .variants
                        .iter()
                        .position(|v| v.name == name)?;
                    Some(Val::Enum(tag as u32, vec![]))
                })();
                return Some(
                    mode.ok_or_else(|| "expected a parameter of the input function".into()),
                );
            }
            Supplied::Name(NameOp::Subject) => {
                return Some(match (&self.subject, args.as_slice()) {
                    (Some(subject), [value]) if subject.represents(value) => subject
                        .name
                        .cloned()
                        .map(Val::Name)
                        .ok_or_else(|| "missing subject name".into()),
                    (
                        _,
                        [
                            Val::Pack {
                                first,
                                len,
                                reversed: false,
                            },
                        ],
                    ) if let Some(Application::RecordView {
                        len: count, name, ..
                    }) = first.checked_sub(1).and_then(|id| self.application(id))
                        && count == len =>
                    {
                        Ok(Val::Name(name.clone()))
                    }
                    _ => Err("expected a named declaration input".into()),
                });
            }
            Supplied::Name(NameOp::Source) => {
                return Some(match args.as_slice() {
                    [Val::Made { index, .. }] => self
                        .spellings
                        .get(*index as usize)
                        .map(|text| Val::Name(text.clone()))
                        .ok_or_else(|| "only an argument has source text".into()),
                    _ => Err("expected an expression argument".into()),
                });
            }
            Supplied::Name(op) => return Some(op.apply(&args)),
            Supplied::Quote(t) => *t,
            Supplied::Array(op, element) => {
                return Some(op.apply(
                    &args,
                    self.collected,
                    element.map(|i| &self.program.types[i]),
                ));
            }
        };
        let f = &self.program.functions[function];
        let mut scalars = 1u64;
        let mut splices = Vec::with_capacity(args.len());
        let before = self.next;
        for (param, arg) in f.params.iter().zip(args) {
            let ty = f.locals[param.local.0].ty;
            let ty = &self.program.types[ty.0];
            let (index, cost) = match arg {
                Val::Made { index, scalars } if opaque(ty) && index < before => (index, scalars),
                Val::Pack {
                    first,
                    len,
                    reversed,
                } if opaque(ty) && first.checked_add(len).is_some_and(|end| end <= before) => {
                    match self.save(Application::Range {
                        first,
                        len,
                        reversed,
                    }) {
                        Ok(index) => (index, u64::from(len).saturating_add(1)),
                        Err(e) => return Some(Err(e)),
                    }
                }
                Val::Name(name) if opaque(ty) => {
                    let size = name.characters.saturating_add(1);
                    match self.save(Application::Text(name)) {
                        Ok(index) => (index, size),
                        Err(e) => return Some(Err(e)),
                    }
                }
                v => {
                    let start = self.next;
                    match self.literal(v, ty, 0) {
                        Ok(index) => (index, u64::from(self.next - start)),
                        Err(e) => return Some(Err(e)),
                    }
                }
            };
            splices.push(index);
            scalars = scalars.saturating_add(cost);
        }
        let result = self.save(Application::Quote {
            template,
            splices: splices.into_boxed_slice(),
        });
        Some(result.map(|index| Val::Made { index, scalars }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generic_parameters_and_fields_have_disjoint_handles() {
        let ops = [NameOp::Parameters, NameOp::ParameterName, NameOp::Field]
            .map(|op| Some(Supplied::Name(op)));
        let names = [Name::literal("T".into()), Name::literal("U".into())];
        let mut host = Builder {
            members: Some(DescriptorNames {
                first: 4,
                names: &names,
            }),
            subject: Some(SubjectView {
                parameters: DescriptorNames {
                    first: 2,
                    names: &names,
                },
                modes: None,
                arities: None,
                attributes: None,
                parameter: 0,
                first: 4,
                len: 2,
                name: None,
            }),
            spellings: &[],
            collected: &[],
            program: &Program::default(),
            supplied: &ops,
            applications: vec![],
            next: 6,
        };
        let pack = |first| Val::Pack {
            first,
            len: 2,
            reversed: false,
        };
        assert!(matches!(
            host.call(0, vec![pack(4)]),
            Some(Ok(Val::Pack {
                first: 2,
                len: 2,
                reversed: false
            }))
        ));
        assert!(host.call(0, vec![pack(2)]).unwrap().is_err());
        for index in 0..8 {
            let arg = || Val::Made { index, scalars: 1 };
            assert_eq!(
                host.call(1, vec![arg()]).unwrap().is_ok(),
                (2..4).contains(&index)
            );
            assert_eq!(
                host.call(2, vec![arg()]).unwrap().is_ok(),
                (4..6).contains(&index)
            );
        }
    }

    #[test]
    fn variant_bindings_are_authorized_fresh_and_metered() {
        let ops = [NameOp::BindVariant, NameOp::Payloads].map(|op| Some(Supplied::Name(op)));
        let mut host = Builder {
            members: None,
            subject: Some(SubjectView {
                parameters: DescriptorNames {
                    first: 0,
                    names: &[],
                },
                modes: None,
                arities: Some(&[0, 2]),
                attributes: None,
                parameter: 0,
                first: 3,
                len: 2,
                name: None,
            }),
            spellings: &[],
            collected: &[],
            program: &Program::default(),
            supplied: &ops,
            applications: vec![],
            next: 5,
        };
        let arg = |index| Val::Made { index, scalars: 1 };
        assert_eq!(host.extra_steps(0, &[arg(4)]), 2);
        assert!(host.call(0, vec![arg(2)]).unwrap().is_err());
        assert!(host.call(1, vec![arg(4)]).unwrap().is_err());
        for index in [5, 8] {
            let binding = host.call(0, vec![arg(4)]).unwrap().unwrap();
            assert!(matches!(binding, Val::Made {index:i,..} if i==index));
            assert!(
                matches!(host.call(1,vec![binding]),Some(Ok(Val::Pack{first,len:2,reversed:false})) if first==index+1)
            );
            assert!(host.call(0, vec![arg(index)]).unwrap().is_err());
            assert!(host.call(1, vec![arg(index + 1)]).unwrap().is_err());
            assert_eq!(
                host.applications[(index - 5) as usize + 2],
                Application::Payload {
                    binding: index,
                    field: 1
                }
            );
        }
        let empty = host.call(0, vec![arg(3)]).unwrap().unwrap();
        assert!(matches!(
            host.call(1, vec![empty]),
            Some(Ok(Val::Pack { len: 0, .. }))
        ));
        assert!(matches!(
            host.payloads(5),
            Some(Val::Pack {
                first: 6,
                len: 2,
                ..
            })
        ));
    }

    #[test]
    fn attribute_lookup_charges_scans_and_materialized_payloads() {
        let rows = [vec![
            Attribute {
                key: 7,
                fields: Some(vec![Some(RecordValue::Scalar(Scalar::Bool(true))); 3]),
            },
            Attribute {
                key: 9,
                fields: Some(vec![Some(RecordValue::Scalar(Scalar::Bool(false)))]),
            },
        ]];
        let ops = [
            NameOp::HasAttribute(7),
            NameOp::GetAttribute(7),
            NameOp::GetAttribute(8),
        ]
        .map(|op| Some(Supplied::Name(op)));
        let host = Builder {
            members: None,
            subject: Some(SubjectView {
                parameters: DescriptorNames {
                    first: 0,
                    names: &[],
                },
                modes: None,
                arities: None,
                attributes: Some(&rows),
                parameter: 0,
                first: 4,
                len: 1,
                name: None,
            }),
            spellings: &[],
            collected: &[],
            program: &Program::default(),
            supplied: &ops,
            applications: vec![],
            next: 5,
        };
        let arg = [Val::Made {
            index: 4,
            scalars: 1,
        }];
        assert_eq!(host.extra_steps(0, &arg), 2);
        assert_eq!(host.extra_steps(1, &arg), 7);
        assert_eq!(host.extra_steps(2, &arg), 3);
    }

    #[test]
    fn field_names_are_available_only_for_the_original_input_handles() {
        let names = [
            Name::literal("before".into()),
            Name::literal("after".into()),
        ];
        for first in [1, 5, u32::MAX - 2] {
            let view = DescriptorNames {
                first,
                names: &names,
            };
            assert_eq!(view.get(first - 1), None);
            assert_eq!(view.get(first).as_deref(), Some(names[0].as_ref()));
            assert_eq!(view.get(first + 1).as_deref(), Some(names[1].as_ref()));
            assert_eq!(view.get(first + 2), None);
            assert_eq!(DescriptorNames { first, names: &[] }.get(first), None);
        }
    }

    #[test]
    fn sparse_results_keep_input_handles_and_copy_cost() {
        let pack = Val::Pack {
            first: 8,
            len: 4,
            reversed: false,
        };
        let empty = ArrayOp::Blank.call(std::slice::from_ref(&pack)).unwrap();
        let element = |index| Val::Made { index, scalars: 1 };
        let add = |xs: &Val, i| ArrayOp::Append.call(&[xs.clone(), element(i)]).unwrap();
        let first = add(&empty, 8);
        let both = add(&first, 10);
        let rev = ArrayOp::Rev.call(std::slice::from_ref(&both)).unwrap();
        let tail = ArrayOp::Tail.call(std::slice::from_ref(&rev)).unwrap();
        let get = ArrayOp::Get { some: 0, none: 1 };
        for (xs, expected) in [
            (&empty, vec![]),
            (&first, vec![8]),
            (&both, vec![8, 10]),
            (&rev, vec![10, 8]),
            (&tail, vec![8]),
        ] {
            assert_eq!(super::super::nodes(xs), 1 + expected.len() as u64);
            assert_eq!(
                ArrayOp::Len.call(std::slice::from_ref(xs)),
                Ok(Val::Int(expected.len() as u128))
            );
            assert_eq!(
                ArrayOp::IsEmpty.call(std::slice::from_ref(xs)),
                Ok(Val::Bool(expected.is_empty()))
            );
            assert!(
                ArrayOp::Index
                    .call(&[xs.clone(), Val::Int(expected.len() as u128)])
                    .is_err()
            );
            for (i, original) in expected.into_iter().enumerate() {
                assert_eq!(
                    ArrayOp::Index.call(&[xs.clone(), Val::Int(i as u128)]),
                    Ok(element(original))
                );
                assert_eq!(
                    get.call(&[xs.clone(), Val::Int(i as u128)]),
                    Ok(Val::Enum(0, vec![element(original)]))
                );
            }
            assert_eq!(
                get.call(&[xs.clone(), Val::Int(u128::MAX)]),
                Ok(Val::Enum(1, vec![]))
            );
        }
        assert!(ArrayOp::Append.call(&[pack, element(11)]).is_err());
        assert!(
            ArrayOp::Append
                .call(&[empty.clone(), Val::Bool(true)])
                .is_err()
        );
        let flags = ArrayOp::Append
            .apply(&[empty, Val::Bool(true)], &[], Some(&Type::Bool))
            .unwrap();
        let args = [flags, Val::Int(0)];
        assert_eq!(
            ArrayOp::Index.apply(&args, &[], Some(&Type::Bool)),
            Ok(Val::Bool(true))
        );
        assert_eq!(
            get.apply(&args, &[], Some(&Type::Bool)),
            Ok(Val::Enum(0, vec![Val::Bool(true)]))
        );
        assert!(get.apply(&args, &[], Some(&Type::U32)).is_err());
        assert!(get.call(&args).is_err());
    }

    #[test]
    fn reversed_ranges_preserve_the_prefix_and_charge_the_same_logical_length() {
        for len in [0, 1, 3, 47] {
            let pack = Val::Pack {
                first: 5,
                len,
                reversed: false,
            };
            let reverse = ArrayOp::Rev.call(std::slice::from_ref(&pack)).unwrap();
            assert_eq!(super::super::nodes(&reverse), u64::from(len));
            assert_eq!(ArrayOp::Rev.call(std::slice::from_ref(&reverse)), Ok(pack));
            let get = ArrayOp::Get { some: 1, none: 0 };
            for i in 0..len {
                assert_eq!(
                    get.call(&[reverse.clone(), Val::Int(i.into())]),
                    Ok(Val::Enum(
                        1,
                        vec![Val::Made {
                            index: 5 + len - i - 1,
                            scalars: 1
                        }]
                    ))
                );
            }
            assert_eq!(
                get.call(&[reverse, Val::Int(len.into())]),
                Ok(Val::Enum(0, vec![]))
            );
        }
    }

    #[test]
    fn each_cursor_has_its_own_position_in_the_same_inputs() {
        let get = ArrayOp::Get { some: 1, none: 0 };
        let values = [
            (5, Scalar::Int(8)),
            (6, Scalar::Int(42)),
            (7, Scalar::Int(21)),
        ];
        for reversed in [false, true] {
            let source = Val::Pack {
                first: 5,
                len: 3,
                reversed,
            };
            let mut cursor = source.clone();
            for n in 0..3 {
                let (i, value) = values[if reversed { 2 - n } else { n }];
                let args = [cursor.clone(), Val::Int(0)];
                assert_eq!(
                    get.apply(&args, &values, Some(&Type::U32)),
                    Ok(Val::Enum(1, vec![value.input(&Type::U32).unwrap()]))
                );
                assert_eq!(
                    get.call(&args),
                    Ok(Val::Enum(
                        1,
                        vec![Val::Made {
                            index: i as u32,
                            scalars: 1
                        }]
                    ))
                );
                assert_eq!(super::super::nodes(&cursor), (3 - n) as u64);
                cursor = ArrayOp::Tail.call(&[cursor]).unwrap();
            }
            assert_eq!(
                get.call(&[cursor.clone(), Val::Int(0)]),
                Ok(Val::Enum(0, vec![]))
            );
            assert_eq!(
                ArrayOp::Tail.call(std::slice::from_ref(&cursor)),
                Ok(cursor)
            );
            assert_eq!(ArrayOp::Len.call(&[source]), Ok(Val::Int(3)));
        }
    }

    #[test]
    fn tuples_keep_their_structure_and_reject_surplus_leaves() {
        use proverb_erase::{Field, Struct, TypeId};
        let mut p = Program::default();
        p.types.extend([
            Type::U32,
            Type::Bool,
            Type::Unit,
            Type::Struct(0),
            Type::Struct(1),
        ]);
        for indices in [[0, 2], [1, 3]] {
            p.structs.push(Struct {
                numbers: vec![],
                foreign: false,
                name: "Tuple".into(),
                linkage: Default::default(),
                copy: true,
                discard: true,
                has_erased_fields: false,
                align: None,
                shared_writes: false,
                fields: indices
                    .into_iter()
                    .enumerate()
                    .map(|(i, t)| Field {
                        name: i.to_string(),
                        ty: TypeId(t),
                    })
                    .collect(),
            });
        }
        let t = &p.types[4];
        let b = Scalar::Bool(true);
        let n = Scalar::Int(43);
        assert_eq!(
            tuple(&p, t, &[b, n]),
            Some(Val::Struct(vec![
                Val::Bool(true),
                Val::Struct(vec![Val::Int(43), Val::Unit])
            ]))
        );
        assert_eq!(tuple(&p, t, &[b]), None);
        assert_eq!(tuple(&p, t, &[n, b]), None);
        assert_eq!(tuple(&p, t, &[b, n, n]), None);
        assert_eq!(tuple(&p, &Type::Unit, &[]), Some(Val::Unit));
        assert_eq!(tuple(&p, &Type::U32, &[n]), None);
        p.structs[0].has_erased_fields = true;
        assert_eq!(tuple(&p, t, &[b, n]), None);
    }

    #[test]
    fn immutable_text_fields_preserve_bytes_and_charge_repeats() {
        use proverb_erase::{Struct, TypeId};
        let mut p = Program::default();
        p.types.push(Type::Struct(0));
        p.structs.push(Struct {
            numbers: vec![],
            foreign: false,
            name: "Name".into(),
            linkage: Default::default(),
            copy: true,
            discard: true,
            has_erased_fields: false,
            align: None,
            shared_writes: false,
            fields: vec![],
        });
        let text = Name::literal("π".into());
        let value = RecordValue::Text(text.clone());
        assert_eq!(value.input(&p, &Type::U32), None);
        let xs = RecordValue::Repeat(Box::new(value), 2);
        let ty = Type::Array(TypeId(0), 2);
        assert_eq!(xs.materialization_steps(), 6);
        assert_eq!(
            xs.input(&p, &ty),
            Some(Val::Array(vec![Val::Name(text); 2]))
        );
        p.structs[0].has_erased_fields = true;
        assert_eq!(xs.input(&p, &ty), None);
    }

    #[test]
    fn nested_record_names_determine_order_and_repeats_charge_each_field() {
        use proverb_erase::{Field, Struct, TypeId};
        let mut p = Program::default();
        p.types.extend([Type::Bool, Type::U32, Type::Struct(0)]);
        p.structs.push(Struct {
            numbers: vec![],
            foreign: false,
            name: "Inner".into(),
            linkage: Default::default(),
            copy: true,
            discard: true,
            has_erased_fields: false,
            align: None,
            shared_writes: false,
            fields: vec![
                Field {
                    name: "z".into(),
                    ty: TypeId(0),
                },
                Field {
                    name: "a".into(),
                    ty: TypeId(1),
                },
            ],
        });
        let value = RecordValue::Record(vec![
            ("a".into(), RecordValue::Scalar(Scalar::Int(3))),
            ("z".into(), RecordValue::Scalar(Scalar::Bool(true))),
        ]);
        let ty = Type::Struct(0);
        let row = Val::Struct(vec![Val::Bool(true), Val::Int(3)]);
        assert_eq!(value.input(&p, &ty), Some(row.clone()));
        let repeated = RecordValue::Repeat(Box::new(value.clone()), 2);
        assert_eq!(repeated.materialization_steps(), 6);
        assert_eq!(
            repeated.input(&p, &Type::Array(TypeId(2), 2)),
            Some(Val::Array(vec![row; 2]))
        );
        p.structs[0].fields[0].name = "new".into();
        assert!(value.input(&p, &ty).is_none());
        assert_eq!(
            RecordValue::Repeat(Box::new(value), u64::MAX).materialization_steps(),
            u64::MAX
        );
    }

    #[test]
    fn array_fields_check_length_elements_and_repetition_cost() {
        use proverb_erase::TypeId;
        let mut p = Program::default();
        p.types.push(Type::U32);
        let ty = Type::Array(TypeId(0), 2);
        let one = RecordValue::Scalar(Scalar::Int(1));
        let pair = RecordValue::Array(vec![one.clone(), one.clone()]);
        let repeat = RecordValue::Repeat(Box::new(one.clone()), 2);
        assert_eq!(
            pair.input(&p, &ty),
            Some(Val::Array(vec![Val::Int(1), Val::Int(1)]))
        );
        assert_eq!(repeat.input(&p, &ty), pair.input(&p, &ty));
        assert_eq!(materialization_steps(&[None, Some(pair), Some(repeat)]), 4);
        assert!(
            RecordValue::Array(vec![one.clone()])
                .input(&p, &ty)
                .is_none()
        );
        assert!(
            RecordValue::Repeat(Box::new(RecordValue::Scalar(Scalar::Bool(false))), 2)
                .input(&p, &ty)
                .is_none()
        );
        let oversized = RecordValue::Repeat(Box::new(one), u64::MAX);
        assert!(oversized.input(&p, &ty).is_none());
        assert_eq!(
            materialization_steps(&[Some(oversized.clone()), Some(oversized)]),
            u64::MAX
        );
    }

    #[test]
    fn unit_variants_follow_the_destination_layout() {
        use proverb_erase::{Enum, TypeId, Variant};
        let mut p = Program::default();
        p.enums.push(Enum {
            tag_values: vec![],
            tag: None,
            name: "Case".into(),
            linkage: Default::default(),
            untagged: false,
            variants: ["Snake", "Camel"]
                .map(|name| Variant {
                    never: false,
                    name: name.into(),
                    fields: vec![],
                })
                .to_vec(),
        });
        let ty = Type::Enum(0);
        let camel = RecordValue::Variant("Camel".into(), vec![]);
        assert!(option_layout(&p, &ty).is_none());
        assert_eq!(camel.input(&p, &ty), Some(Val::Enum(1, vec![])));
        p.enums[0].variants.reverse();
        assert_eq!(camel.input(&p, &ty), Some(Val::Enum(0, vec![])));
        assert!(
            RecordValue::Variant("Absent".into(), vec![])
                .input(&p, &ty)
                .is_none()
        );
        assert!(RecordValue::Scalar(Scalar::Int(0)).input(&p, &ty).is_none());
        p.enums[0].untagged = true;
        assert!(camel.input(&p, &ty).is_none());
        p.enums[0].untagged = false;
        p.enums[0].variants[0].fields.push(TypeId(0));
        assert!(camel.input(&p, &ty).is_none());
    }

    #[test]
    fn options_preserve_absence_and_the_erased_variant_order() {
        use proverb_erase::{Enum, Field, Struct, TypeId, Variant};
        let mut p = Program::default();
        p.types.extend([Type::U32, Type::Bool, Type::Enum(0)]);
        p.structs.push(Struct {
            numbers: vec![],
            foreign: false,
            name: "Flags".into(),
            linkage: Default::default(),
            copy: true,
            discard: true,
            has_erased_fields: false,
            align: None,
            shared_writes: false,
            fields: vec![
                Field {
                    name: "size".into(),
                    ty: TypeId(0),
                },
                Field {
                    name: "flag".into(),
                    ty: TypeId(2),
                },
            ],
        });
        p.enums.push(Enum {
            tag_values: vec![],
            tag: None,
            name: "Option".into(),
            linkage: Default::default(),
            untagged: false,
            variants: vec![
                Variant {
                    never: false,
                    name: "Some".into(),
                    fields: vec![TypeId(1)],
                },
                Variant {
                    never: false,
                    name: "None".into(),
                    fields: vec![],
                },
            ],
        });
        let ty = Type::Struct(0);
        let zero = || Some(RecordValue::Scalar(Scalar::Int(0)));
        assert_eq!(attribute_steps(&p, Some(&ty), &[zero(), None]), 4);
        assert_eq!(
            attribute_steps(
                &p,
                Some(&ty),
                &[zero(), Some(RecordValue::Scalar(Scalar::Bool(false)))]
            ),
            5
        );
        for some in [0, 1] {
            assert_eq!(
                record(&p, &ty, &[zero(), None]),
                Some(Val::Struct(vec![Val::Int(0), Val::Enum(1 - some, vec![])]))
            );
            assert_eq!(
                record(
                    &p,
                    &ty,
                    &[zero(), Some(RecordValue::Scalar(Scalar::Bool(false)))]
                ),
                Some(Val::Struct(vec![
                    Val::Int(0),
                    Val::Enum(some, vec![Val::Bool(false)])
                ]))
            );
            assert!(record(&p, &ty, &[None, None]).is_none());
            assert!(record(&p, &ty, &[zero()]).is_none());
            assert!(record(&p, &ty, &[zero(), zero()]).is_none());
            p.enums[0].variants.reverse();
        }
    }

    #[test]
    fn scalar_access_uses_the_payload_type_and_never_synthesizes_a_handle() {
        let get = ArrayOp::Get { some: 0, none: 1 };
        let args = [
            Val::Pack {
                first: 4,
                len: 2,
                reversed: true,
            },
            Val::Int(0),
        ];
        let constants = [(4, Scalar::Int(13)), (5, Scalar::Int(42))];
        assert_eq!(
            get.apply(&args, &constants, Some(&Type::U32)),
            Ok(Val::Enum(0, vec![Val::Int(42)]))
        );
        assert!(get.apply(&args, &constants, None).is_err());
        assert!(get.apply(&args, &constants, Some(&Type::Bool)).is_err());
        assert!(get.apply(&args, &constants[..1], Some(&Type::U32)).is_err());
        assert!(get.apply(&args, &[], Some(&Type::U32)).is_err());
    }

    #[test]
    fn get_uses_the_checked_variant_order_and_cannot_project_an_expression() {
        let pack = Val::Pack {
            first: 3,
            len: 2,
            reversed: false,
        };
        for (some, none) in [(0, 1), (1, 0)] {
            let op = ArrayOp::Get { some, none };
            for i in [0, 1] {
                assert_eq!(
                    op.call(&[pack.clone(), Val::Int(i)]),
                    Ok(Val::Enum(
                        some,
                        vec![Val::Made {
                            index: 3 + i as u32,
                            scalars: 1
                        }]
                    ))
                );
            }
            for i in [2, u128::MAX] {
                assert_eq!(
                    op.call(&[pack.clone(), Val::Int(i)]),
                    Ok(Val::Enum(none, vec![]))
                );
            }
            assert!(
                op.call(&[
                    Val::Made {
                        index: 3,
                        scalars: 1
                    },
                    Val::Int(0)
                ])
                .is_err()
            );
        }
        assert_eq!(ArrayOp::IsEmpty.call(&[pack]), Ok(Val::Bool(false)));
        assert_eq!(
            ArrayOp::IsEmpty.call(&[Val::Pack {
                first: 0,
                len: 0,
                reversed: false
            }]),
            Ok(Val::Bool(true))
        );
    }
}
