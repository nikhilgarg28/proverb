//! Closed native work items. Numbering is local to an item, in first-use
//! order. A direct call imports a name and signature only. This initial
//! subset has no global data, indirect calls, foreign functions or slots.
use super::{Prepared, VerifiedProgram, native_layout};
use proverb_erase::*;
use std::borrow::Cow;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

pub struct Unit(Program);
impl Unit {
    pub fn program(&self) -> &Program {
        &self.0
    }
}

/// A verified recipe pinned to a revision. The local header contains
/// signatures and layouts. The statements stay in the immutable arena.
/// Only slots mentioning a global number need a relocation.
pub struct UnitPlan {
    source: Arc<Program>,
    root: usize,
    header: Program,
    relocations: Vec<(usize, usize)>,
    digest: OnceLock<[u8; 32]>,
}

impl UnitPlan {
    /// None requests the ordinary eager path for the entire test target.
    pub fn new(verified: &VerifiedProgram, input: &Prepared<'_>, root: usize) -> Option<Self> {
        let p = input.program();
        if !std::ptr::eq(p, verified.0.as_ref()) {
            return None;
        }
        let source = p.functions.get(root)?;
        let mut f = Function {
            name: source.name.clone(),
            linkage: source.linkage.clone(),
            params: source.params.clone(),
            result: source.result,
            locals: source.locals.clone(),
            body: source.body,
            statements: vec![],
        };
        if !input.emits(root) || f.body.is_none() {
            return None;
        }
        let mut cx = Localize {
            source: p,
            output: Program {
                target: p.target,
                types: vec![Type::Unit, Type::Bool, Type::U32, Type::Char],
                ..Default::default()
            },
            types: HashMap::new(),
            functions: HashMap::from([(root, 0)]),
        };
        cx.signature(&mut f)?;
        let mut relocations = Vec::new();
        for (offset, stmt) in source.statements.iter().enumerate() {
            match stmt {
                Stmt::Assign(destination, value) => {
                    local(destination)?;
                    match value {
                        Value::Call(id, args) => {
                            let index = cx.import(*id)?;
                            if *id != index {
                                relocations.push((offset, index));
                            }
                            for a in args {
                                match a {
                                    Arg::Value(o) => operand(o)?,
                                    Arg::Shared(place) | Arg::Mutable(place) => local(place)?,
                                }
                            }
                        }
                        Value::Use(o) | Value::Not(o) => operand(o)?,
                        Value::Prim(op, overflow, a, b)
                            if op.is_comparison()
                                || (matches!(overflow, Overflow::Wrapping | Overflow::Proved)
                                    && matches!(
                                        op,
                                        Op::Add
                                            | Op::Sub
                                            | Op::Mul
                                            | Op::BitAnd
                                            | Op::BitOr
                                            | Op::BitXor
                                    )) =>
                        {
                            operand(a)?;
                            operand(b)?;
                        }
                        Value::Struct(id, args) | Value::Enum(id, _, args) => {
                            let Root::Local(l) = destination.root else {
                                return None;
                            };
                            let mut dest = f.locals[l.0].ty;
                            for &proj in &destination.path {
                                dest = cx.output.project(dest, proj)?;
                            }
                            let index = match cx.output.types[dest.0] {
                                Type::Struct(i) | Type::Enum(i) => i,
                                _ => return None,
                            };
                            if *id != index {
                                relocations.push((offset, index));
                            }
                            for o in args {
                                operand(o)?;
                            }
                        }
                        _ => return None,
                    }
                }
                Stmt::If(o, ..) | Stmt::Case(o, _) | Stmt::Return(o) => operand(o)?,
                Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => local(p)?,
                Stmt::Block(_)
                | Stmt::Loop(..)
                | Stmt::Break(_)
                | Stmt::Continue(_)
                | Stmt::End(_)
                | Stmt::Unreachable => {}
                _ => return None,
            }
        }
        cx.output.functions.insert(0, f);
        // Bound the inline copies. A larger layout can cause the backend
        // to introduce a memmove/memset dependency outside this ABI.
        let layouts = native_layout::layouts(&cx.output).ok()?;
        if layouts.iter().any(|l| l.size > 8) {
            return None;
        }
        Some(Self {
            source: verified.0.clone(),
            root,
            header: cx.output,
            relocations,
            digest: OnceLock::new(),
        })
    }

    fn statements(&self) -> impl ExactSizeIterator<Item = Cow<'_, Stmt>> {
        let mut edits = self.relocations.iter().peekable();
        self.source.functions[self.root]
            .statements
            .iter()
            .enumerate()
            .map(move |(i, s)| {
                if let Some(&&(at, new)) = edits.peek()
                    && at == i
                {
                    edits.next();
                    let mut statement = s.clone();
                    match &mut statement {
                        Stmt::Assign(
                            _,
                            Value::Call(id, _) | Value::Struct(id, _) | Value::Enum(id, _, _),
                        ) => *id = new,
                        _ => unreachable!("only calls and constructors are relocated"),
                    }
                    Cow::Owned(statement)
                } else {
                    Cow::Borrowed(s)
                }
            })
    }

    /// Compiler-version-scoped key. This walks borrowed instructions on
    /// first demand, without packing the record or visiting any callee body.
    pub fn fingerprint(&self) -> [u8; 32] {
        *self
            .digest
            .get_or_init(|| fingerprint(&self.header, self.statements()))
    }

    /// One versioned record per instance. The signature table precedes a
    /// counted stream of instructions. Neither global IDs nor another
    /// function's body occur in the record.
    pub fn pack(&self) -> Result<Vec<u8>, String> {
        let mut bytes =
            postcard::to_extend(&self.header, MAGIC.to_vec()).map_err(|e| e.to_string())?;
        let statements = self.statements();
        bytes = postcard::to_extend(&statements.len(), bytes).map_err(|e| e.to_string())?;
        for s in statements {
            bytes = postcard::to_extend(s.as_ref(), bytes).map_err(|e| e.to_string())?;
        }
        Ok(bytes)
    }

    /// The native backend needs owned arenas. Decode just the requested
    /// instance and bind every field to the qualified revision before use.
    pub fn unpack(&self, bytes: &[u8]) -> Result<Unit, String> {
        let wire = bytes
            .strip_prefix(MAGIC)
            .ok_or("unknown packed IR format")?;
        let ((mut header, statements), rest) =
            postcard::take_from_bytes::<(Program, Vec<Stmt>)>(wire).map_err(|e| e.to_string())?;
        if !rest.is_empty()
            || header != self.header
            || fingerprint(&header, statements.iter()) != self.fingerprint()
        {
            return Err("packed IR does not match the checked instance".into());
        }
        header.functions[0].statements = statements;
        Ok(Unit(header))
    }
}

const MAGIC: &[u8] = b"PVIR\x01";
fn fingerprint(
    header: &Program,
    statements: impl ExactSizeIterator<Item = impl std::borrow::Borrow<Stmt>>,
) -> [u8; 32] {
    // Rust's Hash encoding is build-local. The enclosing cache also
    // includes the exact compiler binary, target and schema version.
    struct Digest(blake3::Hasher);
    impl Hasher for Digest {
        fn write(&mut self, b: &[u8]) {
            self.0.update(b);
        }
        fn finish(&self) -> u64 {
            u64::from_le_bytes(self.0.finalize().as_bytes()[..8].try_into().unwrap())
        }
    }
    let mut h = Digest(blake3::Hasher::new_derive_key("proverb native unit v1"));
    header.hash(&mut h);
    statements.len().hash(&mut h);
    for stmt in statements {
        stmt.borrow().hash(&mut h);
    }
    h.0.finalize().into()
}

fn local(p: &Place) -> Option<()> {
    matches!(p.root, Root::Local(_)).then_some(())
}
fn operand(o: &Operand) -> Option<()> {
    match o {
        Operand::Read(p) => local(p),
        Operand::Unit | Operand::Bool(_) | Operand::U32(_) | Operand::Char(_) => Some(()),
        _ => None,
    }
}

struct Localize<'a> {
    source: &'a Program,
    output: Program,
    types: HashMap<TypeId, TypeId>,
    functions: HashMap<usize, usize>,
}
impl Localize<'_> {
    fn signature(&mut self, f: &mut Function) -> Option<()> {
        f.result = self.ty(f.result)?;
        for l in &mut f.locals {
            l.ty = self.ty(l.ty)?;
        }
        Some(())
    }

    fn import(&mut self, id: usize) -> Option<usize> {
        if let Some(&index) = self.functions.get(&id) {
            return Some(index);
        }
        let f = &self.source.functions[id];
        if f.body.is_none() || !f.linkage.is_internal() {
            return None;
        }
        let mut sig = Function {
            name: f.name.clone(),
            linkage: f.linkage.clone(),
            params: f.params.clone(),
            result: f.result,
            locals: vec![],
            body: None,
            statements: vec![],
        };
        for param in &mut sig.params {
            let ty = f.locals[param.local.0].ty;
            param.local = LocalId(sig.locals.len());
            sig.locals.push(Local {
                name: String::new(),
                ty,
            });
        }
        self.signature(&mut sig)?;
        self.output.functions.push(sig);
        let index = self.output.functions.len(); // zero reserved for root
        self.functions.insert(id, index);
        Some(index)
    }

    fn ty(&mut self, id: TypeId) -> Option<TypeId> {
        if let Some(&new) = self.types.get(&id) {
            return Some(new);
        }
        let original = &self.source.types[id.0];
        let i = match original {
            Type::Unit => 0,
            Type::Bool => 1,
            Type::U32 => 2,
            Type::Char => 3,
            Type::Struct(_) | Type::Enum(_) => self.output.types.len(),
            _ => return None,
        };
        self.types.insert(id, TypeId(i));
        match original {
            Type::Struct(k) => {
                let mut d = self.source.structs[*k].clone();
                self.output
                    .types
                    .push(Type::Struct(self.output.structs.len()));
                let at = self.output.structs.len();
                self.output.structs.push(d.clone());
                for field in &mut d.fields {
                    field.ty = self.ty(field.ty)?;
                }
                self.output.structs[at] = d;
            }
            Type::Enum(k) => {
                let mut d = self.source.enums[*k].clone();
                self.output.types.push(Type::Enum(self.output.enums.len()));
                let at = self.output.enums.len();
                self.output.enums.push(d.clone());
                for v in &mut d.variants {
                    for ty in &mut v.fields {
                        *ty = self.ty(*ty)?;
                    }
                }
                self.output.enums[at] = d;
            }
            _ => {}
        }
        Some(TypeId(i))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Options;

    fn plans(shift: bool, literal: u32) -> (UnitPlan, UnitPlan) {
        let leaf = Function {
            name: "leaf".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: Some(StmtId(0)),
            statements: vec![Stmt::Return(Operand::U32(literal))],
        };
        let at = usize::from(shift);
        let root = Function {
            name: "caller".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![Local {
                name: "result".into(),
                ty: TypeId(0),
            }],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(Place::local(LocalId(0)), Value::Call(at, vec![])),
                Stmt::Return(Operand::Read(Place::local(LocalId(0)))),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        };
        let mut functions = vec![leaf, root];
        if shift {
            functions.insert(
                0,
                Function {
                    name: "unrelated".into(),
                    ..functions[0].clone()
                },
            );
        }
        let program = VerifiedProgram::new(
            Program {
                types: vec![Type::U32, Type::Bool, Type::Unit],
                functions,
                ..Default::default()
            },
            1,
        )
        .unwrap();
        let options = Options::default();
        let prepared = Prepared::for_roots(program.interface(), &options, &[at + 1]).unwrap();
        (
            UnitPlan::new(&program, &prepared, at + 1).unwrap(),
            UnitPlan::new(&program, &prepared, at).unwrap(),
        )
    }

    #[test]
    fn packed_units_ignore_global_indices_and_callee_bodies() {
        let (caller, leaf) = plans(false, 19);
        let (other, edited) = plans(true, 20);
        assert!(caller.digest.get().is_none());
        assert_eq!(caller.fingerprint(), other.fingerprint());
        let packed = caller.pack().unwrap();
        assert_eq!(packed, other.pack().unwrap());
        let unit = other.unpack(&packed).unwrap();
        assert_eq!(unit.program().functions.len(), 2);
        assert_eq!(unit.program().functions[1].name, "leaf");
        assert!(unit.program().functions[1].statements.is_empty());
        assert!(matches!(
            unit.program().functions[0].statements[0],
            Stmt::Assign(_, Value::Call(1, _))
        ));
        assert_ne!(leaf.fingerprint(), edited.fingerprint());
        assert!(edited.unpack(&leaf.pack().unwrap()).is_err());
        assert_eq!(
            edited
                .unpack(&edited.pack().unwrap())
                .unwrap()
                .program()
                .functions[0]
                .statements,
            vec![Stmt::Return(Operand::U32(20))]
        );
    }

    #[test]
    fn packed_units_reject_truncation_version_skew_and_trailing_data() {
        let (plan, _) = plans(false, 42);
        let mut bytes = plan.pack().unwrap();
        for n in 0..bytes.len() {
            assert!(plan.unpack(&bytes[..n]).is_err());
        }
        bytes[4] += 1;
        assert!(plan.unpack(&bytes).is_err());
        bytes[4] -= 1;
        bytes.push(0);
        assert!(plan.unpack(&bytes).is_err());
    }

    #[test]
    fn packed_integers_preserve_extremes() {
        for value in [
            IntegerValue::Signed(i128::MIN),
            IntegerValue::Unsigned(u128::MAX),
        ] {
            let o = Operand::Integer {
                bits: 128,
                signed: matches!(value, IntegerValue::Signed(_)),
                value,
            };
            let bytes = postcard::to_allocvec(&o).unwrap();
            assert_eq!(postcard::from_bytes::<Operand>(&bytes).unwrap(), o);
        }
    }
}
