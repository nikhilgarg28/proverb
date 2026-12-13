//! Closed native work items. Numbering is local to an item, in first-use
//! order. A direct call imports a name and signature only. This initial
//! subset has no global data, indirect calls, foreign functions or slots.
use super::{Prepared, native_layout};
use proverb_erase::*;
use std::collections::HashMap;

pub struct Unit(Program);
impl Unit {
    pub fn program(&self) -> &Program {
        &self.0
    }

    /// None requests the ordinary eager path for the entire test target.
    pub fn extract(input: &Prepared<'_>, root: usize) -> Option<Self> {
        let p = input.program();
        let mut f = p.functions.get(root)?.clone();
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
        for stmt in &mut f.statements {
            match stmt {
                Stmt::Assign(destination, value) => {
                    local(destination)?;
                    match value {
                        Value::Call(id, args) => {
                            *id = cx.import(*id)?;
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
                            *id = match cx.output.types[dest.0] {
                                Type::Struct(i) | Type::Enum(i) => i,
                                _ => return None,
                            };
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
        Some(Self(cx.output))
    }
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
