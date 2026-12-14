use super::placement::{aggregate_views, copy_input, direct_scalars, unused_copies};
use super::{Decl, Job, Kind, Shared};
use crate::abi::{self, Abi, Pass};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use proverb_codegen::{Binding, Result};
use proverb_erase::*;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy)]
struct Value {
    ty: TypeId,
    value: ir::Value,
}
/// The verified helper constructs a one-field untagged value, writes
/// the whole destination and returns unit. Forward checks that the
/// field occupies the entire representation. A scalar argument is read
/// before the store, even when it came from the same address.
fn payload_write(p: &Program, forward: &proverb_codegen::forward::Forward, f: &Function) -> bool {
    if f.linkage.is_internal()
        && let [
            Param {
                local: dst,
                mode: Mode::Mutable,
            },
            Param {
                local: src,
                mode: Mode::Value,
            },
        ] = f.params.as_slice()
        && let Some(id) = f.body
        && let Stmt::Block(block) = &f.statements[id.0]
        && let [pack, write, end, ret] = block.as_slice()
        && let Stmt::Assign(tmp, value @ proverb_erase::Value::Enum(..)) = &f.statements[pack.0]
        && let Some(Operand::Read(field)) = forward.input(value)
        && let Stmt::Assign(out, proverb_erase::Value::Use(Operand::Read(input))) =
            &f.statements[write.0]
        && let Stmt::End(ended) = &f.statements[end.0]
        && let Stmt::Return(Operand::Unit) = &f.statements[ret.0]
        && let Some(local) = tmp.as_local()
    {
        local == *ended
            && local != *src
            && local != *dst
            && tmp == input
            && field.as_local() == Some(*src)
            && out.as_local() == Some(*dst)
            && abi::scalar(p, f.locals[src.0].ty).is_some()
    } else {
        false
    }
}

/// A wrapper that only passes the indexed destination and scalar
/// payload to a verified store. Require the complete block, including
/// the fate of the call's unit result, so checks and effects stay live.
fn indexed_payload_write(
    p: &Program,
    forward: &proverb_codegen::forward::Forward,
    f: &Function,
) -> bool {
    let [
        Param {
            local: dst,
            mode: Mode::Mutable,
        },
        Param {
            local: ix,
            mode: Mode::Value,
        },
        Param {
            local: src,
            mode: Mode::Value,
        },
    ] = f.params.as_slice()
    else {
        return false;
    };
    if !f.linkage.is_internal() || p.types[f.result.0] != Type::Unit {
        return false;
    }
    let Some(body) = f.body else { return false };
    let Stmt::Block(block) = &f.statements[body.0] else {
        return false;
    };
    let [write, tail @ ..] = block.as_slice() else {
        return false;
    };
    let Stmt::Assign(out, proverb_erase::Value::Call(id, args)) = &f.statements[write.0] else {
        return false;
    };
    let Some(tmp) = out.as_local() else {
        return false;
    };
    if f.params.iter().any(|a| a.local == tmp) {
        return false;
    }
    let [Arg::Mutable(a), Arg::Value(Operand::Read(x))] = args.as_slice() else {
        return false;
    };
    if a.root != Root::Local(*dst)
        || a.path.as_slice() != [Proj::Element(Index::Local(*ix))]
        || x.as_local() != Some(*src)
        || !payload_write(p, forward, &p.functions[*id])
    {
        return false;
    }
    match tail {
        [end, ret] => {
            matches!(f.statements[end.0], Stmt::End(x) if x == tmp)
                && matches!(f.statements[ret.0], Stmt::Return(Operand::Unit))
        }
        [ret] => {
            matches!(&f.statements[ret.0], Stmt::Return(Operand::Unit))
                || matches!(&f.statements[ret.0], Stmt::Return(Operand::Read(r)) if r == out)
        }
        _ => false,
    }
}

/// A parameterless, effect-free constructor of a record whose fields
/// are literals or arrays of empty untagged union alternatives. Track
/// only whole locals in one straight-line block. The returned writes
/// are precisely the fields with live bytes, in declaration order.
/// The proof depends on the verified body, never on the callee's name.
fn sparse_record<'a>(p: &Program, f: &'a Function) -> Option<Vec<(usize, &'a Operand)>> {
    use proverb_erase::Value as V;
    if !f.linkage.is_internal()
        || !f.params.is_empty()
        || !matches!(p.types[f.result.0], Type::Struct(_))
    {
        return None;
    }
    let Stmt::Block(ids) = &f.statements[f.body?.0] else {
        return None;
    };
    let (last, init) = ids.split_last()?;
    let Stmt::Return(Operand::Read(out)) = &f.statements[last.0] else {
        return None;
    };
    let out = out.as_local()?;
    let mut empty = None;
    let mut array = None;
    let mut fields = None;
    for id in init {
        match &f.statements[id.0] {
            Stmt::End(x) if *x != out => {
                if Some(*x) == empty {
                    empty = None;
                }
                if Some(*x) == array {
                    array = None;
                }
            }
            Stmt::Assign(dst, V::Enum(e, _, values))
                if values.is_empty() && p.enums[*e].untagged && fields.is_none() =>
            {
                empty = Some(dst.as_local()?);
            }
            Stmt::Assign(dst, V::ArrayRepeat(Operand::Read(src)))
                if Some(src.as_local()?) == empty && fields.is_none() =>
            {
                array = Some(dst.as_local()?);
            }
            Stmt::Assign(dst, V::Struct(_, args))
                if dst.as_local() == Some(out) && fields.is_none() =>
            {
                let mut live = vec![];
                for (i, arg) in args.iter().enumerate() {
                    match arg {
                        Operand::Read(src) if Some(src.as_local()?) == array => (),
                        Operand::Integer { .. }
                        | Operand::U32(_)
                        | Operand::Bool(_)
                        | Operand::Char(_) => live.push((i, arg)),
                        _ => return None,
                    }
                }
                if live.len() == args.len() {
                    return None;
                }
                fields = Some(live);
            }
            _ => return None,
        }
    }
    fields
}

/// Recognize only a complete, effect-free wrapper. Match the verified body
/// rather than a library name. Any additional statement (including a check),
/// projection, reference parameter or change of operand order keeps the call.
fn wrapping_op(f: &Function) -> Option<Op> {
    if !f.linkage.is_internal() {
        return None;
    }
    let [
        Param {
            local: x,
            mode: Mode::Value,
        },
        Param {
            local: y,
            mode: Mode::Value,
        },
    ] = f.params.as_slice()
    else {
        return None;
    };
    let Stmt::Block(block) = &f.statements[f.body?.0] else {
        return None;
    };
    let [assign, ret] = block.as_slice() else {
        return None;
    };
    let Stmt::Assign(
        dst,
        proverb_erase::Value::Prim(
            op @ (Op::Add | Op::Sub | Op::Mul | Op::Shl | Op::Shr),
            Overflow::Wrapping,
            Operand::Read(a),
            Operand::Read(b),
        ),
    ) = &f.statements[assign.0]
    else {
        return None;
    };
    let Stmt::Return(Operand::Read(result)) = &f.statements[ret.0] else {
        return None;
    };
    (dst.as_local().is_some()
        && dst == result
        && a.as_local() == Some(*x)
        && b.as_local() == Some(*y))
    .then_some(*op)
}

struct Lower<'a, 'b> {
    b: FunctionBuilder<'b>,
    shared: &'a Shared<'a>,
    f: &'a Function,
    abi: &'a Abi,
    locals: Vec<Option<ir::Value>>,
    direct: Vec<Option<TypeId>>,
    unused: Vec<bool>,
    sret: Option<ir::Value>,
    refs: HashMap<cranelift_module::FuncId, ir::FuncRef>,
    loops: HashMap<usize, (ir::Block, ir::Block)>,
    breaks: HashSet<usize>,
}
impl Lower<'_, '_> {
    fn scalar(&self, t: TypeId) -> Option<ir::Type> {
        abi::scalar(self.shared.p, t)
    }
    fn type_id(&self, t: Type) -> TypeId {
        self.shared.type_ids[&t]
    }
    fn direct(&self, l: LocalId) -> bool {
        matches!(self.direct.get(l.0), Some(Some(_)))
    }
    fn local(&self, l: LocalId) -> ir::Value {
        self.locals[l.0].expect("local storage or SSA value assigned before use")
    }
    // An alias group can include a by-value parameter whose representative
    // is an earlier temporary. Whichever is bound first owns the slot.
    fn allocate(&mut self, l: LocalId, aliases: &[Option<LocalId>]) -> Result<ir::Value> {
        let mut root = l;
        while self.locals[root.0].is_none()
            && let Some(Some(parent)) = aliases.get(root.0)
        {
            root = *parent;
        }
        let ptr = match self.locals[root.0] {
            Some(ptr) => ptr,
            None => self.stack(self.f.locals[root.0].ty)?,
        };
        self.locals[root.0] = Some(ptr);
        self.locals[l.0] = Some(ptr);
        Ok(ptr)
    }
    fn stack(&mut self, t: TypeId) -> Result<ir::Value> {
        if self.shared.layouts[t.0].size == 0 {
            return Ok(self.b.ins().iconst(types::I64, 0));
        }
        let size = crate::layout::align(self.shared.layouts[t.0].size, 8)?;
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size,
            3,
        ));
        Ok(self.b.ins().stack_addr(types::I64, slot, 0))
    }
    fn offset(&mut self, base: ir::Value, offset: u32) -> ir::Value {
        if offset == 0 {
            base
        } else {
            self.b.ins().iadd_imm_s(base, i64::from(offset))
        }
    }
    fn copy(&mut self, dest: ir::Value, src: ir::Value, size: u32) {
        if size == 0 {
            return;
        }
        // Read before writing, including potentially overlapping addresses.
        self.b.emit_small_memory_copy(
            self.shared.target,
            dest,
            src,
            u64::from(size),
            1,
            1,
            false,
            MemFlagsData::new(),
        );
    }
    fn zero(&mut self, ptr: ir::Value, bytes: u32) {
        if bytes == 0 {
            return;
        }
        self.b.emit_small_memset(
            self.shared.target,
            ptr,
            0,
            u64::from(bytes),
            1,
            MemFlagsData::new(),
        );
    }
    fn load(&mut self, ptr: ir::Value, ty: TypeId) -> Value {
        let value = match self.scalar(ty) {
            Some(t) => self.b.ins().load(t, MemFlagsData::new(), ptr, 0),
            None => ptr,
        };
        Value { ty, value }
    }
    fn store(&mut self, ptr: ir::Value, value: Value) {
        if self.shared.layouts[value.ty.0].size == 0 {
            return;
        }
        if self.scalar(value.ty).is_some() {
            self.b.ins().store(MemFlagsData::new(), value.value, ptr, 0);
        } else {
            self.copy(ptr, value.value, self.shared.layouts[value.ty.0].size);
        }
    }
    /// The address of a place and its type.
    fn place(&mut self, place: &Place) -> (ir::Value, TypeId) {
        let mut path = place.path.as_slice();
        let (mut base, mut ty) = match place.root {
            Root::Local(l) if self.direct(l) => {
                let Some((Proj::Deref, rest)) = path.split_first() else {
                    unreachable!("address of promoted pointer")
                };
                path = rest;
                let Type::Pointer(target) = self.shared.p.types[self.f.locals[l.0].ty.0] else {
                    unreachable!()
                };
                (self.local(l), target)
            }
            Root::Static(id) => (self.static_address(id), self.shared.p.statics[id].ty),
            Root::Local(l) => (self.local(l), self.f.locals[l.0].ty),
        };
        for &proj in path {
            (base, ty) = match proj {
                Proj::Deref => {
                    let Type::Pointer(t) = self.shared.p.types[ty.0] else {
                        unreachable!()
                    };
                    (self.load(base, ty).value, t)
                }
                Proj::Element(ix) => self.element(base, ty, ix),
                Proj::Field(field) => {
                    let offset = self.shared.layouts[ty.0].fields[field];
                    (
                        self.offset(base, offset),
                        self.shared.p.project(ty, proj).unwrap(),
                    )
                }
                Proj::Payload { variant, field } => {
                    let offset = self.shared.layouts[ty.0].variants[variant][field];
                    (
                        self.offset(base, offset),
                        self.shared.p.project(ty, proj).unwrap(),
                    )
                }
            };
        }
        (base, ty)
    }
    /// The addresses of the slot stack's base and top.
    fn slot_stack(&mut self) -> (ir::Value, ir::Value) {
        let (base, top) = self
            .shared
            .slot_stack
            .expect("verified program uses the slot stack");
        (self.data_address(base, true), self.data_address(top, true))
    }
    fn static_address(&mut self, id: usize) -> ir::Value {
        match self.shared.statics[id] {
            Some(id) => self.data_address(id, true),
            None => self.b.ins().iconst(types::I64, 0),
        }
    }
    fn index(&mut self, ix: Index) -> ir::Value {
        match ix {
            Index::Literal(n) => self.b.ins().iconst(types::I64, n as i64),
            Index::Local(l) | Index::Deref(l) => {
                let place = if matches!(ix, Index::Deref(_)) {
                    Place::local(l).deref()
                } else {
                    Place::local(l)
                };
                let v = self.operand(&Operand::Read(place)).value;
                if self.b.func.dfg.value_type(v) == types::I64 {
                    v
                } else {
                    self.b.ins().uextend(types::I64, v)
                }
            }
        }
    }
    fn element(&mut self, base: ir::Value, ty: TypeId, ix: Index) -> (ir::Value, TypeId) {
        let (base, t) = match self.shared.p.types[ty.0] {
            Type::Array(t, _) => (base, t),
            Type::Slice(t) => (
                self.b.ins().load(types::I64, MemFlagsData::new(), base, 0),
                t,
            ),
            _ => unreachable!(),
        };
        let stride = self.shared.layouts[t.0].size;
        if stride == 0 {
            return (self.b.ins().iconst(types::I64, 0), t);
        }
        let ix = self.index(ix);
        let stride = self.b.ins().iconst(types::I64, i64::from(stride));
        let offset = self.b.ins().imul(ix, stride);
        (self.b.ins().iadd(base, offset), t)
    }
    fn place_type(&self, p: &Place) -> TypeId {
        self.shared.p.place_ty(self.f, p)
    }
    fn wide_constant(&mut self, bits: u128) -> ir::Value {
        let lo = self.b.ins().iconst(types::I64, bits as i64);
        let hi = self.b.ins().iconst(types::I64, (bits >> 64) as i64);
        self.b.ins().iconcat(lo, hi)
    }

    /// A 128-bit `+` or `-`, wrapped, and whether the exact result fits.
    fn wide_add_sub(
        &mut self,
        op: Op,
        signed: bool,
        a: ir::Value,
        b: ir::Value,
    ) -> (ir::Value, ir::Value) {
        let add = op == Op::Add;
        let result = if add {
            self.b.ins().iadd(a, b)
        } else {
            self.b.ins().isub(a, b)
        };
        let fits = if signed {
            let signs = self.b.ins().bxor(a, b);
            // Add can overflow when the signs agree, subtract when they differ.
            let risky = if add { self.b.ins().bnot(signs) } else { signs };
            let changed = self.b.ins().bxor(a, result);
            let overflow = self.b.ins().band(risky, changed);
            self.b
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, overflow, 0)
        } else if add {
            self.b
                .ins()
                .icmp(IntCC::UnsignedGreaterThanOrEqual, result, a)
        } else {
            self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, a, b)
        };
        (result, fits)
    }

    /// A 128-bit `*`, wrapped, and whether the exact result fits.
    fn wide_mul(
        &mut self,
        signed: bool,
        mut a: ir::Value,
        mut b: ir::Value,
    ) -> (ir::Value, ir::Value) {
        let negative = if signed {
            let sa = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, a, 0);
            let sb = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, b, 0);
            let na = self.b.ins().ineg(a);
            let nb = self.b.ins().ineg(b);
            a = self.b.ins().select(sa, na, a);
            b = self.b.ins().select(sb, nb, b);
            Some(self.b.ins().bxor(sa, sb))
        } else {
            None
        };
        let (a_lo, a_hi) = self.b.ins().isplit(a);
        let (b_lo, b_hi) = self.b.ins().isplit(b);
        // The high×high term starts at bit 128. Cross products may occupy
        // only the high limb and must fit there together with the low carry.
        let a_hi_nonzero = self.b.ins().icmp_imm_s(IntCC::NotEqual, a_hi, 0);
        let b_hi_nonzero = self.b.ins().icmp_imm_s(IntCC::NotEqual, b_hi, 0);
        let mut overflow = self.b.ins().band(a_hi_nonzero, b_hi_nonzero);
        let lo = self.b.ins().imul(a_lo, b_lo);
        let carry = self.b.ins().umulhi(a_lo, b_lo);
        let (cross_a, oa) = self.b.ins().umul_overflow(a_lo, b_hi);
        let (cross_b, ob) = self.b.ins().umul_overflow(a_hi, b_lo);
        let (hi, oc) = self.b.ins().uadd_overflow(carry, cross_a);
        let (hi, od) = self.b.ins().uadd_overflow(hi, cross_b);
        for flag in [oa, ob, oc, od] {
            overflow = self.b.ins().bor(overflow, flag);
        }
        let fits = self.b.ins().icmp_imm_s(IntCC::Equal, overflow, 0);
        let magnitude = self.b.ins().iconcat(lo, hi);
        if let Some(negative) = negative {
            let max = self.wide_constant(i128::MAX as u128);
            let min_magnitude = self.wide_constant(1u128 << 127);
            let limit = self.b.ins().select(negative, min_magnitude, max);
            let in_range = self
                .b
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, magnitude, limit);
            let fits = self.b.ins().band(fits, in_range);
            let negated = self.b.ins().ineg(magnitude);
            (self.b.ins().select(negative, negated, magnitude), fits)
        } else {
            (magnitude, fits)
        }
    }

    fn wide_div_rem(&mut self, op: Op, signed: bool, a: ir::Value, b: ir::Value) -> ir::Value {
        // `div_rem` has excluded a zero divisor and `MIN / -1`.
        let idx = 2 * usize::from(op == Op::Mod) + usize::from(signed);
        let decl = &self.shared.imports.wide_div_rem.as_ref().unwrap()[idx];
        let reference = self.reference(decl);
        let call = self.b.ins().call(reference, &[a, b]);
        self.b.inst_results(call)[0]
    }

    /// Division and remainder in a mode (`issues/ir-primitive-modes.md`): a
    /// zero divisor aborts unless proved absent; `MIN / -1` aborts when
    /// checked and is `MIN` when wrapping; `MIN % -1` is 0. The machine
    /// instruction is only ever given a divisor it cannot trap on.
    /// A shift by a count of any integer type (issues/ir-primitive-modes.md):
    /// `>>` is floor division by `2^n` and never aborts; wrapping and
    /// proved `<<` give `a * 2^n` modulo `2^bits`; checked `<<` aborts
    /// unless `a * 2^n` fits. A negative count aborts. The machine shift
    /// masks its count, so a count of at least `bits` is replaced by 0 and
    /// its result chosen apart.
    #[allow(clippy::too_many_arguments)]
    fn shift(
        &mut self,
        op: Op,
        mode: Overflow,
        signed: bool,
        bits: u32,
        a: ir::Value,
        n: ir::Value,
        count_signed: bool,
    ) -> ir::Value {
        if count_signed {
            let nonnegative = self
                .b
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, n, 0);
            self.require(nonnegative, 13);
        }
        let n = if self.b.func.dfg.value_type(n) == types::I64 {
            n
        } else {
            self.b.ins().uextend(types::I64, n)
        };
        let big = self
            .b
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, n, i64::from(bits));
        let zero64 = self.b.ins().iconst(types::I64, 0);
        let count = self.b.ins().select(big, zero64, n);
        let ty = self.b.func.dfg.value_type(a);
        let zero = if bits == 128 {
            self.wide_constant(0)
        } else {
            self.b.ins().iconst(ty, 0)
        };
        let right = |this: &mut Self, v: ir::Value| {
            if signed {
                this.b.ins().sshr(v, count)
            } else {
                this.b.ins().ushr(v, count)
            }
        };
        if op == Op::Shr {
            let r = right(self, a);
            let fill = if signed {
                self.b.ins().sshr_imm_u(a, i64::from(bits - 1))
            } else {
                zero
            };
            return self.b.ins().select(big, fill, r);
        }
        let r = self.b.ins().ishl(a, count);
        let value = self.b.ins().select(big, zero, r);
        if matches!(mode, Overflow::Checked | Overflow::Flag) {
            let back = right(self, r);
            let exact = self.b.ins().icmp(IntCC::Equal, back, a);
            let small = self.b.ins().bxor_imm_u(big, 1);
            let kept = self.b.ins().band(small, exact);
            let is_zero = self.b.ins().icmp(IntCC::Equal, a, zero);
            let fits = self.b.ins().bor(is_zero, kept);
            return self.overflow(mode, value, fits, 12);
        }
        value
    }
    fn div_rem(
        &mut self,
        op: Op,
        mode: Overflow,
        signed: bool,
        bits: u32,
        a: ir::Value,
        mut b: ir::Value,
    ) -> ir::Value {
        if mode != Overflow::Proved {
            let nonzero = if bits == 128 {
                let zero = self.wide_constant(0);
                self.b.ins().icmp(IntCC::NotEqual, b, zero)
            } else {
                self.b.ins().icmp_imm_s(IntCC::NotEqual, b, 0)
            };
            self.require(nonzero, 9);
        }
        let mut wrapped = None;
        if signed {
            let minus_one = if bits == 128 {
                let m = self.wide_constant(u128::MAX);
                self.b.ins().icmp(IntCC::Equal, b, m)
            } else {
                self.b.ins().icmp_imm_s(IntCC::Equal, b, -1)
            };
            let is_min = if bits == 128 {
                let min = self.wide_constant(i128::MIN as u128);
                self.b.ins().icmp(IntCC::Equal, a, min)
            } else {
                let min = -(1i128 << (bits - 1)) as i64;
                self.b.ins().icmp_imm_s(IntCC::Equal, a, min)
            };
            let overflow = self.b.ins().band(is_min, minus_one);
            if op == Op::Div && mode == Overflow::Checked {
                let fits = self.b.ins().bxor_imm_u(overflow, 1);
                self.require(fits, 8);
            }
            if op == Op::Mod || mode == Overflow::Wrapping {
                // x / -1 is -x and x % -1 is 0: divide by 1 instead, so the
                // instruction never sees MIN / -1, and fix the quotient up.
                let ty = self.b.func.dfg.value_type(b);
                let one = if bits == 128 {
                    self.wide_constant(1)
                } else {
                    self.b.ins().iconst(ty, 1)
                };
                b = self.b.ins().select(minus_one, one, b);
                wrapped = Some(minus_one);
            }
        }
        let value = if bits == 128 {
            self.wide_div_rem(op, signed, a, b)
        } else {
            match (op, signed) {
                (Op::Div, true) => self.b.ins().sdiv(a, b),
                (Op::Div, false) => self.b.ins().udiv(a, b),
                (_, true) => self.b.ins().srem(a, b),
                (_, false) => self.b.ins().urem(a, b),
            }
        };
        match (op, wrapped) {
            (Op::Div, Some(minus_one)) => {
                let negated = self.b.ins().ineg(a);
                self.b.ins().select(minus_one, negated, value)
            }
            _ => value,
        }
    }

    /// An integer converted to another integer type of at most 64 bits.
    fn convert(&mut self, mode: Overflow, v: Value, to: TypeId) -> ir::Value {
        let shape = |t: &Type| match *t {
            Type::U32 => (32, false),
            Type::Integer { bits, signed } => (bits, signed),
            _ => unreachable!("verified conversion"),
        };
        let (fb, fs) = shape(&self.shared.p.types[v.ty.0]);
        let (tb, ts) = shape(&self.shared.p.types[to.0]);
        let target = self.scalar(to).unwrap();
        if fb == 128 || tb == 128 {
            return self.wide_convert(mode, v.value, (fb, fs), (tb, ts), target);
        }
        let wide = if fb == 64 {
            v.value
        } else if fs {
            self.b.ins().sextend(types::I64, v.value)
        } else {
            self.b.ins().uextend(types::I64, v.value)
        };
        let value = if tb == 64 {
            wide
        } else {
            self.b.ins().ireduce(target, wide)
        };
        if matches!(mode, Overflow::Checked | Overflow::Flag) {
            let max_t: u64 = if ts {
                (1u64 << (tb - 1)) - 1
            } else if tb == 64 {
                u64::MAX
            } else {
                (1u64 << tb) - 1
            };
            let mut fits = vec![];
            if fs {
                let lo = if ts { -(1i128 << (tb - 1)) as i64 } else { 0 };
                fits.push(
                    self.b
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, wide, lo),
                );
                if max_t <= i64::MAX as u64 {
                    fits.push(self.b.ins().icmp_imm_s(
                        IntCC::SignedLessThanOrEqual,
                        wide,
                        max_t as i64,
                    ));
                }
            } else if max_t != u64::MAX {
                fits.push(self.b.ins().icmp_imm_u(
                    IntCC::UnsignedLessThanOrEqual,
                    wide,
                    max_t as i64,
                ));
            }
            let yes = self.b.ins().iconst(types::I8, 1);
            let fits = fits
                .into_iter()
                .fold(yes, |all, f| self.b.ins().band(all, f));
            return self.overflow(mode, value, fits, 11);
        }
        value
    }

    /// A conversion where one side is 128 bits wide. The exact value fits
    /// when converting the result back gives the source again, and, between
    /// signednesses, the value is not negative.
    fn wide_convert(
        &mut self,
        mode: Overflow,
        x: ir::Value,
        (fb, fs): (u32, bool),
        (tb, ts): (u32, bool),
        target: ir::Type,
    ) -> ir::Value {
        let extend = |b: &mut FunctionBuilder<'_>, v: ir::Value, signed: bool| {
            if signed {
                b.ins().sextend(types::I128, v)
            } else {
                b.ins().uextend(types::I128, v)
            }
        };
        let wide = if fb == 128 {
            x
        } else {
            extend(&mut self.b, x, fs)
        };
        let value = if tb == 128 {
            wide
        } else {
            self.b.ins().ireduce(target, wide)
        };
        if !matches!(mode, Overflow::Checked | Overflow::Flag) {
            return value;
        }
        let back = if tb == 128 {
            value
        } else {
            extend(&mut self.b, value, ts)
        };
        let mut fits = self.b.ins().icmp(IntCC::Equal, back, wide);
        if fs != ts {
            // The source's sign, or for an unsigned source the result's.
            let signed = if fs { wide } else { back };
            let nonnegative = self
                .b
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, signed, 0);
            fits = self.b.ins().band(fits, nonnegative);
        }
        self.overflow(mode, value, fits, 11)
    }

    fn operand(&mut self, o: &Operand) -> Value {
        match *o {
            Operand::Integer {
                bits,
                signed,
                value,
            } => {
                let ty = self.type_id(if bits == 32 && !signed {
                    Type::U32
                } else {
                    Type::Integer { bits, signed }
                });
                let scalar = self.scalar(ty).unwrap();
                let value = if bits == 128 {
                    self.wide_constant(value.bits())
                } else {
                    self.b.ins().iconst(scalar, value.bits() as i64)
                };
                Value { ty, value }
            }
            Operand::Function(id) => {
                let f = &self.shared.p.functions[id];
                let ty = self.type_id(Type::FnPtr(
                    f.params
                        .iter()
                        .map(|a| (a.mode, f.locals[a.local.0].ty))
                        .collect(),
                    f.result,
                ));
                let r = self.reference(self.shared.functions[id].as_ref().unwrap());
                Value {
                    ty,
                    value: self.b.ins().func_addr(types::I64, r),
                }
            }
            Operand::Read(ref p) => {
                if let Some(l) = p.as_local()
                    && let Some(&Some(ty)) = self.direct.get(l.0)
                {
                    return Value {
                        ty,
                        value: self.local(l),
                    };
                }
                let (ptr, ty) = self.place(p);
                self.load(ptr, ty)
            }
            Operand::U32(n) => Value {
                ty: self.type_id(Type::U32),
                value: self.b.ins().iconst(types::I32, i64::from(n)),
            },
            Operand::Char(n) => Value {
                ty: self.type_id(Type::Char),
                value: self.b.ins().iconst(types::I32, i64::from(n)),
            },
            Operand::Bool(b) => Value {
                ty: self.type_id(Type::Bool),
                value: self.b.ins().iconst(types::I8, i64::from(b)),
            },
            Operand::Unit => Value {
                ty: self.type_id(Type::Unit),
                value: self.b.ins().iconst(types::I64, 0),
            },
            Operand::SizeOf(t) | Operand::AlignOf(t) => {
                let l = &self.shared.layouts[t.0];
                let n = if matches!(o, Operand::SizeOf(_)) {
                    l.size
                } else {
                    l.align
                };
                let ty = self.shared.p.usize_type();
                let word = if self.shared.p.pointer_bits() == 32 {
                    types::I32
                } else {
                    types::I64
                };
                Value {
                    ty: self.type_id(ty),
                    value: self.b.ins().iconst(word, i64::from(n)),
                }
            }
        }
    }
    fn reference(&mut self, decl: &Decl) -> ir::FuncRef {
        if let Some(r) = self.refs.get(&decl.id) {
            return *r;
        }
        let signature = self.b.func.import_signature(decl.abi.sig.clone());
        let name = self
            .b
            .func
            .declare_imported_user_function(ir::UserExternalName {
                namespace: 0,
                index: decl.id.as_u32(),
            });
        let r = self.b.func.import_function(ir::ExtFuncData {
            name: ir::ExternalName::user(name),
            signature,
            colocated: decl.local,
            patchable: false,
        });
        self.refs.insert(decl.id, r);
        r
    }
    fn raw_call(&mut self, decl: &Decl, args: &[ir::Value]) -> Vec<ir::Value> {
        let r = self.reference(decl);
        let call = self.b.ins().call(r, args);
        self.b.inst_results(call).to_vec()
    }
    fn data_address(&mut self, id: cranelift_module::DataId, colocated: bool) -> ir::Value {
        let name = self
            .b
            .func
            .declare_imported_user_function(ir::UserExternalName {
                namespace: 1,
                index: id.as_u32(),
            });
        let global = self
            .b
            .func
            .create_global_value(ir::GlobalValueData::Symbol {
                name: ir::ExternalName::user(name),
                offset: 0.into(),
                colocated,
                tls: false,
            });
        self.b.ins().symbol_value(types::I64, global)
    }
    fn abort(&mut self, message: usize) {
        let addr = self.data_address(self.shared.messages[message].0, true);
        let stderr = self.data_address(self.shared.stderr, false);
        let stream = self
            .b
            .ins()
            .load(types::I64, MemFlagsData::new(), stderr, 0);
        self.raw_call(&self.shared.imports.fputs, &[addr, stream]);
        self.raw_call(&self.shared.imports.abort, &[]);
        self.b.ins().trap(ir::TrapCode::user(1).unwrap());
    }
    fn require(&mut self, condition: ir::Value, message: usize) {
        let yes = self.b.create_block();
        let no = self.b.create_block();
        self.b.ins().brif(condition, yes, &[], no, &[]);
        self.b.switch_to_block(no);
        self.abort(message);
        self.b.switch_to_block(yes);
    }
    /// An operation's value under its mode, given whether its exact result
    /// `fits`: a checked one aborts with `message` unless it does, and a
    /// flag is whether it does not.
    fn overflow(
        &mut self,
        mode: Overflow,
        value: ir::Value,
        fits: ir::Value,
        message: usize,
    ) -> ir::Value {
        match mode {
            Overflow::Flag => self.b.ins().bxor_imm_u(fits, 1),
            Overflow::Checked => {
                self.require(fits, message);
                value
            }
            Overflow::Proved | Overflow::Wrapping => value,
        }
    }
    /// Marshal through padded temporary storage: loading an entire eightbyte
    /// directly from a small struct field could read beyond its allocation.
    fn padded(&mut self, value: Value) -> Result<ir::Value> {
        let ptr = self.stack(value.ty)?;
        self.zero(
            ptr,
            crate::layout::align(self.shared.layouts[value.ty.0].size, 8)?,
        );
        self.store(ptr, value);
        Ok(ptr)
    }
    fn chunks(&mut self, value: Value, n: usize) -> Result<Vec<ir::Value>> {
        let ptr = self.padded(value)?;
        Ok((0..n)
            .map(|i| {
                self.b
                    .ins()
                    .load(types::I64, MemFlagsData::new(), ptr, (i * 8) as i32)
            })
            .collect())
    }
    fn call(&mut self, decl: &Decl, result: TypeId, values: &[Value]) -> Result<Value> {
        let mut args = Vec::new();
        let out = if decl.abi.sret {
            Some(self.stack(result)?)
        } else {
            None
        };
        if let Some(ptr) = out {
            args.push(ptr);
        }
        for (value, pass) in values.iter().zip(&decl.abi.args) {
            match pass {
                Pass::Scalar(_) | Pass::Pointer => args.push(value.value),
                Pass::Chunks(n) => args.extend(self.chunks(*value, *n)?),
                Pass::Stack(_) => args.push(self.padded(*value)?),
                Pass::Void => (),
            }
        }
        let returned = self.raw_call(decl, &args);
        let value = match decl.abi.result {
            Pass::Pointer => self.load(out.unwrap(), result),
            Pass::Scalar(_) => Value {
                ty: result,
                value: returned[0],
            },
            Pass::Void => Value {
                ty: result,
                value: self.b.ins().iconst(types::I64, 0),
            },
            Pass::Chunks(_) => {
                let ptr = self.stack(result)?;
                for (i, value) in returned.iter().enumerate() {
                    self.b
                        .ins()
                        .store(MemFlagsData::new(), *value, ptr, (i * 8) as i32);
                }
                self.load(ptr, result)
            }
            Pass::Stack(_) => unreachable!(),
        };
        Ok(value)
    }
    fn write_record(&mut self, dst: ir::Value, ty: TypeId, fields: &[(usize, &Operand)]) {
        for &(i, arg) in fields {
            let value = self.operand(arg);
            let ptr = self.offset(dst, self.shared.layouts[ty.0].fields[i]);
            self.store(ptr, value);
        }
    }
    fn return_(&mut self, value: Value) -> Result<()> {
        let returned = match self.abi.result {
            Pass::Scalar(_) => vec![value.value],
            Pass::Pointer => {
                self.store(self.sret.unwrap(), value);
                vec![]
            }
            Pass::Chunks(n) => self.chunks(value, n)?,
            Pass::Void => vec![],
            Pass::Stack(_) => unreachable!(),
        };
        self.b.ins().return_(&returned);
        Ok(())
    }
    fn arguments(&mut self) -> Vec<Value> {
        self.f
            .params
            .iter()
            .map(|a| {
                let ty = self.f.locals[a.local.0].ty;
                if a.mode == Mode::Value {
                    self.load(self.local(a.local), ty)
                } else {
                    Value {
                        ty,
                        value: self.local(a.local),
                    }
                }
            })
            .collect()
    }
    fn call_args(&mut self, args: &[Arg]) -> Vec<Value> {
        args.iter()
            .map(|a| match a {
                Arg::Value(o) => self.operand(o),
                Arg::Shared(p) | Arg::Mutable(p) => {
                    let (value, ty) = self.place(p);
                    Value { ty, value }
                }
            })
            .collect()
    }
    fn value(&mut self, value: &proverb_erase::Value, expected: TypeId) -> Result<Value> {
        Ok(match value {
            proverb_erase::Value::Array(os) => {
                let Type::Array(t, _) = self.shared.p.types[expected.0] else {
                    unreachable!()
                };
                let ptr = self.stack(expected)?;
                let stride = self.shared.layouts[t.0].size;
                for (i, o) in os.iter().enumerate() {
                    let value = self.operand(o);
                    let dest = self.offset(ptr, (i as u32) * stride);
                    self.store(dest, value);
                }
                Value {
                    ty: expected,
                    value: ptr,
                }
            }
            proverb_erase::Value::ArrayRepeat(o) => {
                let Type::Array(t, count) = self.shared.p.types[expected.0] else {
                    unreachable!()
                };
                let ptr = self.stack(expected)?;
                let stride = self.shared.layouts[t.0].size;
                if stride != 0 {
                    let elem = self.operand(o);
                    self.store(ptr, elem);
                    let mut filled = 1;
                    while filled < count {
                        let copy = filled.min(count - filled);
                        let dst = self.offset(ptr, filled as u32 * stride);
                        self.copy(dst, ptr, copy as u32 * stride);
                        filled += copy;
                    }
                }
                Value {
                    ty: expected,
                    value: ptr,
                }
            }
            proverb_erase::Value::Range(place, lo, hi) => {
                let (ptr, ty) = self.place(place);
                let (base, _) = self.element(ptr, ty, *lo);
                let a = self.index(*lo);
                let b = self.index(*hi);
                let len = self.b.ins().isub(b, a);
                let len = self.b.ins().ireduce(types::I32, len);
                let ptr = self.stack(expected)?;
                self.b.ins().store(MemFlagsData::new(), base, ptr, 0);
                self.b.ins().store(MemFlagsData::new(), len, ptr, 8);
                Value {
                    ty: expected,
                    value: ptr,
                }
            }
            proverb_erase::Value::Len(p, bits) => {
                let (ptr, ty) = self.place(p);
                let value = match self.shared.p.types[ty.0] {
                    Type::Array(_, n) => self.b.ins().iconst(types::I32, n as i64),
                    Type::Slice(_) => self.b.ins().load(types::I32, MemFlagsData::new(), ptr, 8),
                    _ => unreachable!(),
                };
                let value = if *bits == 64 {
                    self.b.ins().uextend(types::I64, value)
                } else {
                    value
                };
                Value {
                    ty: expected,
                    value,
                }
            }
            proverb_erase::Value::CallPtr(o, args) => {
                let pointer = self.operand(o);
                let Type::FnPtr(params, result) = &self.shared.p.types[pointer.ty.0] else {
                    unreachable!()
                };
                let result = *result;
                let abi = Abi::signature(self.shared.p, params.iter().copied(), result);
                let values = self.call_args(args);
                let out = if abi.sret {
                    Some(self.stack(result)?)
                } else {
                    None
                };
                let mut operands: Vec<_> = out.into_iter().collect();
                operands.extend(
                    values
                        .iter()
                        .zip(&abi.args)
                        .filter(|(_, p)| !matches!(p, Pass::Void))
                        .map(|(v, _)| v.value),
                );
                let sig = self.b.func.import_signature(abi.sig);
                let call = self.b.ins().call_indirect(sig, pointer.value, &operands);
                match abi.result {
                    Pass::Scalar(_) => Value {
                        ty: result,
                        value: self.b.inst_results(call)[0],
                    },
                    Pass::Pointer => self.load(out.unwrap(), result),
                    Pass::Void => Value {
                        ty: result,
                        value: self.b.ins().iconst(types::I64, 0),
                    },
                    _ => unreachable!(),
                }
            }
            proverb_erase::Value::Use(o) => self.operand(o),
            proverb_erase::Value::StorageSlot(o)
            | proverb_erase::Value::SlotArray(o)
            | proverb_erase::Value::CharConversion(o)
            | proverb_erase::Value::FloatBitConversion(o) => Value {
                ty: expected,
                value: self.operand(o).value,
            },
            proverb_erase::Value::Prim(op, mode, a, b) => {
                let left = self.operand(a);
                let operand_ty = self.shared.p.types[left.ty.0].clone();
                let a = left.value;
                let right = self.operand(b);
                let count_signed = matches!(
                    self.shared.p.types[right.ty.0],
                    Type::Integer { signed: true, .. }
                );
                let b = right.value;
                let signed = matches!(operand_ty, Type::Integer { signed: true, .. });
                let bits = match operand_ty {
                    Type::Integer { bits, .. } => bits,
                    _ => 32,
                };
                // A flag is a `bool`: whether the exact result does not fit.
                let result_ty = if *mode == Overflow::Flag {
                    Type::Bool
                } else {
                    operand_ty.clone()
                };
                let (value, ty) = match (op, mode) {
                    (Op::Add | Op::Sub | Op::Mul, Overflow::Checked | Overflow::Flag) => {
                        let (value, fits) = match (op, signed) {
                            (Op::Add | Op::Sub, _) if bits == 128 => {
                                self.wide_add_sub(*op, signed, a, b)
                            }
                            (_, _) if bits == 128 => self.wide_mul(signed, a, b),
                            _ => {
                                let (value, overflow) = match (op, signed) {
                                    (Op::Add, true) => self.b.ins().sadd_overflow(a, b),
                                    (Op::Add, false) => self.b.ins().uadd_overflow(a, b),
                                    (Op::Sub, true) => self.b.ins().ssub_overflow(a, b),
                                    (Op::Sub, false) => self.b.ins().usub_overflow(a, b),
                                    (Op::Mul, true) => self.b.ins().smul_overflow(a, b),
                                    _ => self.b.ins().umul_overflow(a, b),
                                };
                                (value, self.b.ins().icmp_imm_s(IntCC::Equal, overflow, 0))
                            }
                        };
                        let message = match op {
                            Op::Add => 0,
                            Op::Sub => 1,
                            _ => 2,
                        };
                        (self.overflow(*mode, value, fits, message), result_ty)
                    }
                    // Wrapping and proved arithmetic is the machine's.
                    (Op::Add, _) => (self.b.ins().iadd(a, b), operand_ty),
                    (Op::Sub, _) => (self.b.ins().isub(a, b), operand_ty),
                    (Op::Mul, _) => (self.b.ins().imul(a, b), operand_ty),
                    (Op::Div | Op::Mod, _) => {
                        (self.div_rem(*op, *mode, signed, bits, a, b), operand_ty)
                    }
                    (Op::Shl | Op::Shr, _) => (
                        self.shift(*op, *mode, signed, bits, a, b, count_signed),
                        result_ty,
                    ),
                    (Op::BitAnd, _) => (self.b.ins().band(a, b), operand_ty),
                    (Op::BitOr, _) => (self.b.ins().bor(a, b), operand_ty),
                    (Op::BitXor, _) => (self.b.ins().bxor(a, b), operand_ty),
                    (Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge, _) => {
                        let cc = match (op, signed) {
                            (Op::Eq, _) => IntCC::Equal,
                            (Op::Ne, _) => IntCC::NotEqual,
                            (Op::Lt, true) => IntCC::SignedLessThan,
                            (Op::Lt, false) => IntCC::UnsignedLessThan,
                            (Op::Le, true) => IntCC::SignedLessThanOrEqual,
                            (Op::Le, false) => IntCC::UnsignedLessThanOrEqual,
                            (Op::Gt, true) => IntCC::SignedGreaterThan,
                            (Op::Gt, false) => IntCC::UnsignedGreaterThan,
                            (_, true) => IntCC::SignedGreaterThanOrEqual,
                            (_, false) => IntCC::UnsignedGreaterThanOrEqual,
                        };
                        (self.b.ins().icmp(cc, a, b), Type::Bool)
                    }
                };
                Value {
                    ty: self.type_id(ty),
                    value,
                }
            }
            proverb_erase::Value::Count(op, o) => {
                let v = self.operand(o);
                let bits = match self.shared.p.types[v.ty.0] {
                    Type::U32 => 32,
                    Type::Integer { bits, .. } => bits,
                    _ => unreachable!("verified bit count"),
                };
                let n = match op {
                    proverb_erase::CountOp::Ones => self.b.ins().popcnt(v.value),
                    proverb_erase::CountOp::LeadingZeros => self.b.ins().clz(v.value),
                    proverb_erase::CountOp::TrailingZeros => self.b.ins().ctz(v.value),
                };
                // The count, at most 128, as a `u32`.
                let value = match bits {
                    32 => n,
                    b if b < 32 => self.b.ins().uextend(types::I32, n),
                    _ => self.b.ins().ireduce(types::I32, n),
                };
                Value {
                    ty: self.type_id(Type::U32),
                    value,
                }
            }
            proverb_erase::Value::Not(o) => {
                let v = self.operand(o);
                let value = if self.shared.p.types[v.ty.0] == Type::Bool {
                    self.b.ins().bxor_imm_u(v.value, 1)
                } else {
                    self.b.ins().bnot(v.value)
                };
                Value { ty: v.ty, value }
            }
            proverb_erase::Value::Neg(mode, o) => {
                let v = self.operand(o);
                let Type::Integer { bits, .. } = self.shared.p.types[v.ty.0] else {
                    unreachable!("verified negation")
                };
                let fits = if bits == 128 {
                    let zero = self.b.ins().iconst(types::I64, 0);
                    let top = self.b.ins().iconst(types::I64, i64::MIN);
                    let min = self.b.ins().iconcat(zero, top);
                    self.b.ins().icmp(IntCC::NotEqual, v.value, min)
                } else {
                    let min = -(1i128 << (bits - 1)) as i64;
                    self.b.ins().icmp_imm_s(IntCC::NotEqual, v.value, min)
                };
                let negated = self.b.ins().ineg(v.value);
                let value = self.overflow(*mode, negated, fits, 10);
                let ty = if *mode == Overflow::Flag {
                    self.type_id(Type::Bool)
                } else {
                    v.ty
                };
                Value { ty, value }
            }
            proverb_erase::Value::Convert(mode, o, to) => {
                let v = self.operand(o);
                let value = self.convert(*mode, v, *to);
                let ty = if *mode == Overflow::Flag {
                    self.type_id(Type::Bool)
                } else {
                    *to
                };
                Value { ty, value }
            }
            proverb_erase::Value::Call(id, args) => {
                if let Some(place) = self
                    .shared
                    .forward
                    .borrowed_place(&self.shared.p.functions[*id], args)
                {
                    let (value, _) = self.place(&place);
                    return Ok(Value {
                        ty: expected,
                        value,
                    });
                }
                if let [Arg::Mutable(dst), Arg::Value(src)] = args.as_slice()
                    && payload_write(
                        self.shared.p,
                        &self.shared.forward,
                        &self.shared.p.functions[*id],
                    )
                {
                    let (ptr, _) = self.place(dst);
                    let value = self.operand(src);
                    self.store(ptr, value);
                    return Ok(self.operand(&Operand::Unit));
                }
                if let [
                    Arg::Mutable(dst),
                    Arg::Value(Operand::Read(index)),
                    Arg::Value(src),
                ] = args.as_slice()
                    && let Some(ix) = Index::of_place(index)
                    && indexed_payload_write(
                        self.shared.p,
                        &self.shared.forward,
                        &self.shared.p.functions[*id],
                    )
                {
                    let (ptr, _) = self.place(&dst.clone().element(ix));
                    let value = self.operand(src);
                    self.store(ptr, value);
                    return Ok(self.operand(&Operand::Unit));
                }
                if let [Arg::Value(a), Arg::Value(b)] = args.as_slice()
                    && let Some(op) = wrapping_op(&self.shared.p.functions[*id])
                {
                    return self.value(
                        &proverb_erase::Value::Prim(op, Overflow::Wrapping, a.clone(), b.clone()),
                        expected,
                    );
                }
                let values = self.call_args(args);
                self.call(
                    self.shared.functions[*id].as_ref().unwrap(),
                    self.shared.p.functions[*id].result,
                    &values,
                )?
            }
            proverb_erase::Value::Struct(s, fields) => {
                let ty = self.type_id(Type::Struct(*s));
                let ptr = self.stack(ty)?;
                self.zero(ptr, self.shared.layouts[ty.0].size);
                for (i, field) in fields.iter().enumerate() {
                    let value = self.operand(field);
                    let dest = self.offset(ptr, self.shared.layouts[ty.0].fields[i]);
                    self.store(dest, value);
                }
                Value { ty, value: ptr }
            }
            proverb_erase::Value::Enum(e, variant, fields) => {
                let ty = self.type_id(Type::Enum(*e));
                let ptr = self.stack(ty)?;
                self.zero(ptr, self.shared.layouts[ty.0].size);
                // a union stores no tag (`types.union`)
                if !self.shared.p.enums[*e].untagged {
                    let tag = self.b.ins().iconst(types::I32, *variant as i64);
                    self.b.ins().store(MemFlagsData::new(), tag, ptr, 0);
                }
                for (i, field) in fields.iter().enumerate() {
                    let value = self.operand(field);
                    let dest = self.offset(ptr, self.shared.layouts[ty.0].variants[*variant][i]);
                    self.store(dest, value);
                }
                Value { ty, value: ptr }
            }
            proverb_erase::Value::Address(p) => {
                let (value, t) = self.place(p);
                Value {
                    ty: self.type_id(Type::Pointer(t)),
                    value,
                }
            }
            proverb_erase::Value::Load(l) => {
                let ptr = self.load(self.local(*l), self.f.locals[l.0].ty);
                let Type::Pointer(t) = self.shared.p.types[ptr.ty.0] else {
                    unreachable!()
                };
                self.load(ptr.value, t)
            }
            proverb_erase::Value::PointerCast(o, ty) => Value {
                ty: *ty,
                value: self.operand(o).value,
            },
            proverb_erase::Value::Slot(size, align) => {
                let size = self.operand(size).value;
                let align = self.operand(align).value;
                let (base, top) = self.slot_stack();
                let mark = self.b.ins().load(types::I64, MemFlagsData::new(), top, 0);
                let bump = self.b.ins().iadd(mark, align);
                let bump = self.b.ins().iadd_imm_s(bump, -1);
                let mask = self.b.ins().ineg(align);
                let at = self.b.ins().band(bump, mask);
                let bytes = proverb_erase::SLOT_STACK_BYTES as i64;
                let big = self.b.ins().icmp_imm_u(
                    IntCC::UnsignedGreaterThan,
                    align,
                    proverb_erase::SLOT_ALIGN as i64,
                );
                let past = self
                    .b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedGreaterThan, at, bytes);
                let limit = self.b.ins().iconst(types::I64, bytes);
                let room = self.b.ins().isub(limit, at);
                let over = self.b.ins().icmp(IntCC::UnsignedGreaterThan, size, room);
                let bad = self.b.ins().bor(big, past);
                let bad = self.b.ins().bor(bad, over);
                let ok = self.b.ins().bxor_imm_u(bad, 1);
                self.require(ok, 14);
                let end = self.b.ins().iadd(at, size);
                self.b.ins().store(MemFlagsData::new(), end, top, 0);
                Value {
                    ty: expected,
                    value: self.b.ins().iadd(base, at),
                }
            }
            proverb_erase::Value::SlotMark => {
                let (_, top) = self.slot_stack();
                Value {
                    // the host's `usize`: this backend builds for the host
                    ty: self.type_id(self.shared.p.usize_type()),
                    value: self.b.ins().load(types::I64, MemFlagsData::new(), top, 0),
                }
            }
            proverb_erase::Value::Offset(base, bytes) => {
                let base = self.operand(base).value;
                let bytes = self.operand(bytes).value;
                Value {
                    ty: expected,
                    value: self.b.ins().iadd(base, bytes),
                }
            }
        })
    }
    /// Return whether control can reach the following statement.
    fn stmt(&mut self, id: StmtId) -> Result<bool> {
        match &self.f.statements[id.0] {
            Stmt::SlotRelease(mark) => {
                let mark = self.operand(mark).value;
                let (_, top) = self.slot_stack();
                self.b.ins().store(MemFlagsData::new(), mark, top, 0);
            }
            Stmt::CopyBytes(dst, src, n) => {
                let dst = self.operand(dst).value;
                let src = self.operand(src).value;
                let n = self.operand(n).value;
                self.b.call_memcpy(self.shared.target, dst, src, n);
            }
            Stmt::Block(ss) => {
                for s in proverb_codegen::emitted_block(self.shared.p, self.f, ss) {
                    if !self.stmt(s)? {
                        return Ok(false);
                    }
                }
            }
            // Literal zero cannot alias the destination or run code. Emit the
            // fill there, avoiding a second array on the stack and a copy.
            Stmt::Assign(
                p,
                proverb_erase::Value::ArrayRepeat(
                    Operand::U32(0)
                    | Operand::Integer {
                        value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
                        ..
                    },
                ),
            ) => {
                let (ptr, ty) = self.place(p);
                self.zero(ptr, self.shared.layouts[ty.0].size);
            }
            // A nullary union variant has neither a tag nor a live
            // payload. Evaluate the destination, but do not clear storage.
            Stmt::Assign(p, proverb_erase::Value::Enum(e, _, fields))
                if fields.is_empty() && self.shared.p.enums[*e].untagged =>
            {
                self.place(p);
            }
            Stmt::Assign(p, v) => {
                if p.as_local()
                    .is_some_and(|x| self.unused.get(x.0) == Some(&true))
                {
                    return Ok(true);
                }
                if let Some(dst) = p.as_local()
                    && self.direct(dst)
                {
                    let ty = self.direct[dst.0].unwrap();
                    let value = if let Some(input) = self.shared.forward.input(v) {
                        let src = self.operand(input);
                        // A transparent aggregate used as a scalar arrives
                        // as an address. Read its payload at the conversion.
                        if self.scalar(src.ty).is_none() {
                            self.load(src.value, ty).value
                        } else {
                            src.value
                        }
                    } else {
                        self.value(v, ty)?.value
                    };
                    self.locals[dst.0] = Some(value);
                    return Ok(true);
                }
                if let proverb_erase::Value::Call(id, args) = v
                    && args.is_empty()
                    && let Some(fields) =
                        sparse_record(self.shared.p, &self.shared.p.functions[*id])
                {
                    let (ptr, ty) = self.place(p);
                    self.write_record(ptr, ty, &fields);
                    return Ok(true);
                }
                let value = if let Some(input) = copy_input(&self.shared.forward, v) {
                    // Placement leaves this single-definition result
                    // unallocated until the source projection is reached.
                    if let Some(dst) = p.as_local()
                        && self.locals[dst.0].is_none()
                        && let Some(place) = input.as_place()
                    {
                        self.locals[dst.0] = Some(self.place(place).0);
                        return Ok(true);
                    }
                    if let Some(a) = input.as_place().and_then(Place::as_local)
                        && let Some(b) = p.as_local()
                        && !self.direct(a)
                        && self.locals[a.0] == self.locals[b.0]
                    {
                        return Ok(true);
                    }
                    self.operand(input)
                } else {
                    self.value(v, self.place_type(p))?
                };
                let (ptr, _) = self.place(p);
                self.store(ptr, value);
            }
            Stmt::If(o, a, b) => {
                let condition = self.operand(o).value;
                let yes = self.b.create_block();
                let no = self.b.create_block();
                let join = self.b.create_block();
                self.b.ins().brif(condition, yes, &[], no, &[]);
                self.b.switch_to_block(yes);
                let yf = self.stmt(*a)?;
                if yf {
                    self.b.ins().jump(join, &[]);
                }
                self.b.switch_to_block(no);
                let nf = self.stmt(*b)?;
                if nf {
                    self.b.ins().jump(join, &[]);
                }
                if !yf && !nf {
                    return Ok(false);
                }
                self.b.switch_to_block(join);
            }
            Stmt::Case(_, arms)
            | Stmt::CasePlace(_, arms)
            | Stmt::CaseMove(_, arms)
            | Stmt::CaseShared(_, arms) => {
                let (saved, ty) = match &self.f.statements[id.0] {
                    Stmt::Case(o, _) => {
                        let value = self.operand(o);
                        let slot = self.stack(value.ty)?;
                        self.store(slot, value);
                        (slot, value.ty)
                    }
                    Stmt::CasePlace(p, _) | Stmt::CaseMove(p, _) | Stmt::CaseShared(p, _) => {
                        self.place(p)
                    }
                    _ => unreachable!(),
                };
                let tag = self.b.ins().load(types::I32, MemFlagsData::new(), saved, 0);
                let join = self.b.create_block();
                let invalid = self.b.create_block();
                let blocks = arms
                    .iter()
                    .map(|_| self.b.create_block())
                    .collect::<Vec<_>>();
                let mut switch = Switch::new();
                for (arm, block) in arms.iter().zip(&blocks) {
                    switch.set_entry(arm.variant as u128, *block);
                }
                switch.emit(&mut self.b, tag, invalid);
                self.b.switch_to_block(invalid);
                self.abort(6);
                let mut falls = false;
                for (arm, block) in arms.iter().zip(blocks) {
                    self.b.switch_to_block(block);
                    for (i, &l) in arm.binds.iter().enumerate() {
                        let ptr =
                            self.offset(saved, self.shared.layouts[ty.0].variants[arm.variant][i]);
                        let field = self.f.locals[l.0].ty;
                        let value = if matches!(self.f.statements[id.0], Stmt::CaseShared(..)) {
                            let Type::Pointer(t) = self.shared.p.types[field.0] else {
                                unreachable!()
                            };
                            Value {
                                ty: field,
                                value: if self.shared.layouts[t.0].size == 0 {
                                    self.b.ins().iconst(types::I64, 0)
                                } else {
                                    ptr
                                },
                            }
                        } else {
                            self.load(ptr, field)
                        };
                        self.store(self.local(l), value);
                    }
                    if self.stmt(arm.body)? {
                        falls = true;
                        self.b.ins().jump(join, &[]);
                    }
                }
                if !falls {
                    return Ok(false);
                }
                self.b.switch_to_block(join);
            }
            Stmt::Loop(label, body) => {
                let head = self.b.create_block();
                let exit = self.b.create_block();
                self.loops.insert(*label, (head, exit));
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                if self.stmt(*body)? {
                    self.b.ins().jump(head, &[]);
                }
                self.loops.remove(label);
                // A body may break an enclosing loop; only this label creates a
                // reachable successor for this loop itself.
                if !self.breaks.contains(label) {
                    return Ok(false);
                }
                self.b.switch_to_block(exit);
            }
            Stmt::Break(label) => {
                self.b.ins().jump(self.loops[label].1, &[]);
                return Ok(false);
            }
            Stmt::Continue(label) => {
                self.b.ins().jump(self.loops[label].0, &[]);
                return Ok(false);
            }
            Stmt::Return(o) => {
                let value = self.operand(o);
                self.return_(value)?;
                return Ok(false);
            }
            Stmt::Unreachable => {
                self.b.ins().trap(ir::TrapCode::user(2).unwrap());
                return Ok(false);
            }
            Stmt::Abort => {
                self.abort(4);
                return Ok(false);
            }
            Stmt::End(_) => (),
            Stmt::Assert(o) => {
                let value = self.operand(o);
                self.require(value.value, 3);
            }
            Stmt::Store(l, o) => {
                let ptr = self.load(self.local(*l), self.f.locals[l.0].ty).value;
                let value = self.operand(o);
                self.store(ptr, value);
            }
        }
        Ok(true)
    }
    fn trusted(&mut self, id: usize) -> Result<()> {
        let args = self.arguments();
        let value = match &self.shared.bindings[&self.f.name] {
            Binding::AllocU32 => {
                let size = self.b.ins().iconst(types::I64, 4);
                let ptr = self.raw_call(&self.shared.imports.malloc, &[size])[0];
                let present = self.b.ins().icmp_imm_s(IntCC::NotEqual, ptr, 0);
                self.require(present, 5);
                Value {
                    ty: self.f.result,
                    value: ptr,
                }
            }
            Binding::InitU32 => {
                self.store(args[0].value, args[1]);
                self.operand(&Operand::Unit)
            }
            Binding::ReadU32 | Binding::TakeU32 => self.load(args[0].value, self.f.result),
            Binding::FreeU32 => {
                self.raw_call(&self.shared.imports.free, &[args[0].value]);
                self.operand(&Operand::Unit)
            }
            Binding::External(_) => {
                self.call(&self.shared.imports.external[&id], self.f.result, &args)?
            }
        };
        self.return_(value)
    }
}
pub(super) fn function(func: &mut ir::Function, shared: &Shared<'_>, job: &Job) -> Result<()> {
    let id = match job.kind {
        Kind::Core(id) | Kind::Trusted(id) | Kind::Export(id) | Kind::Entry(id) => id,
    };
    let f = &shared.p.functions[id];
    let mut context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(func, &mut context);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let params = b.block_params(entry).to_vec();
    let mut lower = Lower {
        b,
        shared,
        f,
        abi: &job.decl.abi,
        locals: vec![None; f.locals.len()],
        direct: vec![],
        unused: vec![],
        sret: job.decl.abi.sret.then(|| params[0]),
        refs: HashMap::new(),
        loops: HashMap::new(),
        breaks: f
            .statements
            .iter()
            .filter_map(|s| {
                if let Stmt::Break(l) = s {
                    Some(*l)
                } else {
                    None
                }
            })
            .collect(),
    };
    let (mut aliases, mut views) = (vec![], vec![]);
    if matches!(job.kind, Kind::Core(_)) {
        (aliases, views) = shared.forward.placement(shared.p, f);
        if aliases.is_empty() {
            aliases = shared.forward.after_loop(shared.p, f, |id| {
                payload_write(shared.p, &shared.forward, &shared.p.functions[id])
            });
        }
        if shared.forward.enabled() {
            lower.direct = direct_scalars(shared.p, f, &shared.forward);
            if !lower.direct.is_empty() {
                lower.unused = unused_copies(f);
                if aliases.is_empty() {
                    views = aggregate_views(shared.p, f, &shared.forward);
                }
                // Each member of a shared storage group must keep using
                // its common address, including the group's representative.
                for (i, parent) in aliases.iter().enumerate() {
                    if let Some(x) = parent {
                        lower.direct[i] = None;
                        lower.direct[x.0] = None;
                    }
                }
            }
        }
    }
    let mut next = usize::from(job.decl.abi.sret);
    for (a, pass) in f.params.iter().zip(&job.decl.abi.args) {
        // A borrow already comes with an address. Allocating its entire
        // pointee before replacing the address reserves dead stack space.
        if a.mode != Mode::Value && !matches!(pass, Pass::Void) {
            lower.locals[a.local.0] = Some(params[next]);
            next += 1;
            continue;
        }
        let ptr = lower.allocate(a.local, &aliases)?;
        let ty = f.locals[a.local.0].ty;
        match pass {
            Pass::Scalar(_) => {
                lower.store(
                    ptr,
                    Value {
                        ty,
                        value: params[next],
                    },
                );
                next += 1;
            }
            Pass::Pointer | Pass::Stack(_) => {
                lower.copy(ptr, params[next], shared.layouts[ty.0].size);
                next += 1;
            }
            Pass::Chunks(n) => {
                for i in 0..*n {
                    lower
                        .b
                        .ins()
                        .store(MemFlagsData::new(), params[next + i], ptr, (i * 8) as i32);
                }
                next += n;
            }
            Pass::Void => (),
        }
    }
    match job.kind {
        Kind::Core(_)
            if lower.sret.is_some()
                && let Some(fields) = sparse_record(shared.p, f) =>
        {
            lower.write_record(lower.sret.unwrap(), f.result, &fields);
            lower.b.ins().return_(&[]);
        }
        Kind::Core(_) => {
            // ABI adapters only touch their arguments. Reserve body
            // temporaries once, in the actual implementation's entry block.
            for i in 0..f.locals.len() {
                if lower.locals[i].is_none()
                    && lower.unused.get(i) != Some(&true)
                    && !lower.direct(LocalId(i))
                    && !views.get(i).copied().unwrap_or(false)
                {
                    lower.allocate(LocalId(i), &aliases)?;
                }
            }
            if lower.stmt(f.body.unwrap())? {
                lower.abort(7);
            }
        }
        Kind::Trusted(id) => lower.trusted(id)?,
        Kind::Entry(id) => {
            let value = lower.call(shared.functions[id].as_ref().unwrap(), f.result, &[])?;
            let status = if shared.p.types[f.result.0] == Type::Unit {
                lower.b.ins().iconst(types::I32, 0)
            } else {
                let mask = lower.b.ins().iconst(types::I32, 255);
                lower.b.ins().band(value.value, mask)
            };
            lower.b.ins().return_(&[status]);
        }
        Kind::Export(id) => {
            let args = lower.arguments();
            let value = lower.call(shared.functions[id].as_ref().unwrap(), f.result, &args)?;
            lower.return_(value)?;
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize(shared.target);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_record_keeps_live_fields_and_requires_a_fresh_empty_array() {
        use proverb_erase::Value as V;
        let mut p = Program {
            types: vec![
                Type::U32,
                Type::Enum(0),
                Type::Array(TypeId(1), 2048),
                Type::Struct(0),
            ],
            enums: vec![Enum {
                name: "State".into(),
                linkage: Linkage::Internal,
                untagged: true,
                variants: vec![
                    Variant {
                        name: "Blank".into(),
                        fields: vec![],
                    },
                    Variant {
                        name: "Live".into(),
                        fields: vec![TypeId(0)],
                    },
                ],
            }],
            structs: vec![Struct {
                name: "Record".into(),
                linkage: Linkage::Internal,
                copy: false,
                discard: true,
                has_erased_fields: true,
                fields: vec![
                    Field {
                        name: "items".into(),
                        ty: TypeId(2),
                    },
                    Field {
                        name: "index".into(),
                        ty: TypeId(0),
                    },
                ],
            }],
            ..Default::default()
        };
        let loc = |i| Place::local(LocalId(i));
        let mut f = Function {
            name: "make".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(3),
            locals: [1, 2, 3]
                .map(|i| Local {
                    name: String::new(),
                    ty: TypeId(i),
                })
                .to_vec(),
            body: Some(StmtId(4)),
            statements: vec![
                Stmt::Assign(loc(0), V::Enum(0, 0, vec![])),
                Stmt::Assign(loc(1), V::ArrayRepeat(Operand::Read(loc(0)))),
                Stmt::Assign(
                    loc(2),
                    V::Struct(0, vec![Operand::Read(loc(1)), Operand::U32(23)]),
                ),
                Stmt::Return(Operand::Read(loc(2))),
                Stmt::Block((0..4).map(StmtId).collect()),
            ],
        };
        assert_eq!(sparse_record(&p, &f), Some(vec![(1, &Operand::U32(23))]));
        p.enums[0].untagged = false;
        assert!(sparse_record(&p, &f).is_none());
        p.enums[0].untagged = true;
        let init = f.statements[0].clone();
        f.statements[0] = Stmt::Assign(loc(0), V::Enum(0, 1, vec![Operand::U32(7)]));
        assert!(sparse_record(&p, &f).is_none());
        f.statements[0] = init;
        f.statements.push(Stmt::End(LocalId(1)));
        f.statements[4] = Stmt::Block([0, 1, 5, 2, 3].map(StmtId).to_vec());
        assert!(sparse_record(&p, &f).is_none());
        f.statements[5] = Stmt::Assign(loc(1), V::Call(1, vec![]));
        assert!(sparse_record(&p, &f).is_none());
    }

    fn payload_fixture() -> (Program, Function) {
        use proverb_erase::Value as V;
        let types = [Type::Enum(0), Type::U32, Type::Unit];
        let p = Program {
            types: types.to_vec(),
            enums: vec![Enum {
                name: "Wrapper".into(),
                linkage: Linkage::Internal,
                untagged: true,
                variants: vec![
                    Variant {
                        name: "Absent".into(),
                        fields: vec![],
                    },
                    Variant {
                        name: "Present".into(),
                        fields: vec![TypeId(1)],
                    },
                ],
            }],
            ..Default::default()
        };
        let local = |i| Place::local(LocalId(i));
        let f = Function {
            name: "arbitrary".into(),
            linkage: Linkage::Internal,
            params: vec![
                Param {
                    local: LocalId(0),
                    mode: Mode::Mutable,
                },
                Param {
                    local: LocalId(1),
                    mode: Mode::Value,
                },
            ],
            result: TypeId(2),
            locals: [0, 1, 0]
                .into_iter()
                .map(|i| Local {
                    name: String::new(),
                    ty: TypeId(i),
                })
                .collect(),
            body: Some(StmtId(4)),
            statements: vec![
                Stmt::Assign(local(2), V::Enum(0, 1, vec![Operand::Read(local(1))])),
                Stmt::Assign(local(0), V::Use(Operand::Read(local(2)))),
                Stmt::End(LocalId(2)),
                Stmt::Return(Operand::Unit),
                Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2), StmtId(3)]),
            ],
        };
        (p, f)
    }

    #[test]
    fn pointer_promotion_distinguishes_the_pointer_from_its_pointee() {
        use proverb_erase::Value as V;
        let (mut p, mut f) = payload_fixture();
        p.types.push(Type::Pointer(TypeId(1)));
        f.locals[2].ty = TypeId(3);
        let ptr = Place::local(LocalId(2));
        f.statements[0] = Stmt::Assign(ptr.clone(), V::Address(Place::local(LocalId(1))));
        f.statements[1] = Stmt::Assign(ptr.clone().deref(), V::Use(Operand::U32(3)));
        let plan = proverb_codegen::forward::Forward::default();
        assert_eq!(direct_scalars(&p, &f, &plan), [None, None, Some(TypeId(3))]);
        for v in [
            V::Address(ptr.clone()),
            V::Call(0, vec![Arg::Shared(ptr.clone())]),
            V::CallPtr(Operand::Read(ptr.clone()), vec![Arg::Mutable(ptr.clone())]),
            V::Load(LocalId(2)),
        ] {
            f.statements[1] = Stmt::Assign(Place::local(LocalId(0)), v);
            assert!(direct_scalars(&p, &f, &plan)[2].is_none());
        }
        f.statements[1] = Stmt::Loop(0, StmtId(2));
        assert!(direct_scalars(&p, &f, &plan).is_empty());
    }

    #[test]
    fn discarded_copy_chain_keeps_observed_values_and_dynamic_indices() {
        use proverb_erase::Value as V;
        let (_, mut f) = payload_fixture();
        f.locals.push(f.locals[1].clone());
        let local = |id| Place::local(LocalId(id));
        let copy = |i, j| Stmt::Assign(local(i), V::Use(Operand::Read(local(j))));
        f.statements = vec![
            copy(2, 1),
            copy(3, 2),
            Stmt::End(LocalId(3)),
            Stmt::Return(Operand::Unit),
        ];
        assert_eq!(unused_copies(&f), [false, false, true, true]);
        for use_ in [
            Stmt::Return(Operand::Read(local(3))),
            Stmt::Assign(local(0), V::Address(local(3))),
            Stmt::Assign(local(0), V::Call(0, vec![Arg::Shared(local(3))])),
            Stmt::Assign(
                local(0),
                V::Range(local(1), Index::Local(LocalId(3)), Index::Literal(5)),
            ),
            Stmt::Assign(
                local(0).element(Index::Deref(LocalId(3))),
                V::Use(Operand::U32(0)),
            ),
            Stmt::Return(Operand::Read(local(0).element(Index::Local(LocalId(3))))),
            Stmt::Assign(local(3), V::Use(Operand::U32(5))),
        ] {
            f.statements[2] = use_;
            assert_eq!(unused_copies(&f), [false; 4]);
        }
        f.statements[2] = Stmt::Loop(0, StmtId(0));
        assert!(unused_copies(&f).is_empty());
    }

    #[test]
    fn aggregate_transfer_and_immediate_read_have_different_escape_rules() {
        use proverb_codegen::forward::Forward;
        use proverb_erase::Value as V;
        let (mut p, mut f) = payload_fixture();
        let a = TypeId(p.types.len());
        p.types.push(Type::Array(TypeId(1), 2));
        let ptr = TypeId(p.types.len());
        p.types.push(Type::Pointer(a));
        f.params.clear();
        f.locals[0].ty = a;
        f.locals[1].ty = a;
        f.locals[2].ty = ptr;
        let plan = Forward::default();
        let place = |i| Place::local(LocalId(i));
        let borrow = |i| Stmt::Assign(place(2), V::Address(place(i)));
        let copy = Stmt::Assign(place(1), V::SlotArray(Operand::Read(place(0))));
        let read = |i| {
            Stmt::Assign(
                place(2),
                V::Call(
                    1,
                    vec![Arg::Value(Operand::Read(
                        place(i).element(Index::Literal(0)),
                    ))],
                ),
            )
        };
        let init = Stmt::Assign(place(0), V::ArrayRepeat(Operand::U32(7)));
        let can_share = |mut f: Function, mut body: Vec<Stmt>| {
            f.body = Some(StmtId(body.len()));
            body.push(Stmt::Block((0..body.len()).map(StmtId).collect()));
            f.statements = body;
            aggregate_views(&p, &f, &plan)[1]
        };
        // An unexposed source hands storage to a fresh owner.
        assert!(can_share(
            f.clone(),
            vec![init.clone(), copy.clone(), borrow(1)]
        ));
        // The original must stay independent if either address escapes.
        for which in [0, 1] {
            assert!(!can_share(
                f.clone(),
                vec![init.clone(), borrow(which), copy.clone(), borrow(1)]
            ));
        }
        assert!(!can_share(
            f.clone(),
            vec![init.clone(), copy.clone(), borrow(1), read(0)]
        ));
        // Previously borrowed storage can be read before anyone calls
        // out or writes through another address.
        assert!(can_share(
            f.clone(),
            vec![init.clone(), borrow(0), copy.clone(), read(1)]
        ));
        assert!(!can_share(
            f.clone(),
            vec![init.clone(), borrow(0), copy.clone(), read(0), read(1)]
        ));
        assert!(!can_share(f, vec![init, borrow(0), copy, read(1), read(1)]));
    }

    #[test]
    fn scalar_wrapper_must_be_full_and_used_only_for_array_elements() {
        use proverb_codegen::{forward::Forward, native_layout::layouts};
        use proverb_erase::Value as V;
        let (mut p, mut f) = payload_fixture();
        p.types.push(Type::Array(TypeId(0), 3));
        let plan = Forward::analyze(&p, &layouts(&p).unwrap());
        f.locals[0].ty = TypeId(3);
        let src = Place::local(LocalId(2));
        let dst = Place::local(LocalId(0));
        for v in [
            V::ArrayRepeat(Operand::Read(src.clone())),
            V::Array(vec![Operand::Read(src.clone()); 3]),
        ] {
            f.statements[1] = Stmt::Assign(dst.clone(), v);
            assert_eq!(direct_scalars(&p, &f, &plan)[2], Some(TypeId(1)));
        }
        for v in [
            V::Address(src.clone()),
            V::Use(Operand::Read(src.clone())),
            V::Call(0, vec![Arg::Shared(src.clone())]),
        ] {
            f.statements[2] = Stmt::Assign(dst.clone(), v);
            assert_eq!(direct_scalars(&p, &f, &plan)[2], None);
        }
        f.statements[2] = Stmt::Assign(src, V::Enum(0, 0, vec![]));
        assert_eq!(direct_scalars(&p, &f, &plan)[2], None);
    }

    #[test]
    fn indexed_store_requires_the_right_index_and_no_other_effects() {
        use proverb_codegen::{forward::Forward, native_layout::layouts};
        use proverb_erase::Value as V;
        let (mut p, store) = payload_fixture();
        p.functions.push(store);
        p.types.push(Type::Array(TypeId(0), 8));
        p.types.push(p.usize_type());
        let local = |i| Place::local(LocalId(i));
        let assign = |i| {
            Stmt::Assign(
                local(3),
                V::Call(
                    0,
                    vec![
                        Arg::Mutable(local(0).element(i)),
                        Arg::Value(Operand::Read(local(2))),
                    ],
                ),
            )
        };
        let mut f = Function {
            name: "store_at".into(),
            linkage: Linkage::Internal,
            params: vec![
                Param {
                    local: LocalId(0),
                    mode: Mode::Mutable,
                },
                Param {
                    local: LocalId(1),
                    mode: Mode::Value,
                },
                Param {
                    local: LocalId(2),
                    mode: Mode::Value,
                },
            ],
            result: TypeId(2),
            locals: [3, 4, 1, 2]
                .into_iter()
                .map(|i| Local {
                    name: String::new(),
                    ty: TypeId(i),
                })
                .collect(),
            body: Some(StmtId(3)),
            statements: vec![
                assign(Index::Local(LocalId(1))),
                Stmt::End(LocalId(3)),
                Stmt::Return(Operand::Unit),
                Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
            ],
        };
        let plan = Forward::analyze(&p, &layouts(&p).unwrap());
        assert!(indexed_payload_write(&p, &plan, &f));
        assert!(!indexed_payload_write(&p, &Forward::default(), &f));
        f.statements[0] = assign(Index::Literal(0));
        assert!(!indexed_payload_write(&p, &plan, &f));
        f.statements[0] = assign(Index::Local(LocalId(1)));
        f.statements[1] = Stmt::Assert(Operand::Bool(false));
        assert!(!indexed_payload_write(&p, &plan, &f));
        f.statements[3] = Stmt::Block(vec![StmtId(0), StmtId(2)]);
        assert!(indexed_payload_write(&p, &plan, &f));
        p.functions[0].statements[2] = Stmt::Assert(Operand::Bool(false));
        assert!(!indexed_payload_write(&p, &plan, &f));
    }

    #[test]
    fn payload_write_requires_a_complete_single_store() {
        use proverb_codegen::{forward::Forward, native_layout::layouts};
        use proverb_erase::Value as V;
        let (mut p, mut f) = payload_fixture();
        let local = |i| Place::local(LocalId(i));
        let plan = Forward::analyze(&p, &layouts(&p).unwrap());
        assert!(payload_write(&p, &plan, &f));
        assert!(!payload_write(&p, &Forward::default(), &f));
        let original = f.clone();
        f.statements.push(Stmt::Assert(Operand::Bool(false)));
        f.statements[4] = Stmt::Block(vec![StmtId(0), StmtId(5), StmtId(1), StmtId(2), StmtId(3)]);
        assert!(!payload_write(&p, &plan, &f));
        f = original.clone();
        f.statements[1] = Stmt::Assign(local(2), V::Use(Operand::Read(local(2))));
        assert!(!payload_write(&p, &plan, &f));
        f = original.clone();
        f.statements[0] = Stmt::Assign(local(2), V::Enum(0, 1, vec![Operand::U32(9)]));
        assert!(!payload_write(&p, &plan, &f));
        p.enums[0].untagged = false;
        let tagged = Forward::analyze(&p, &layouts(&p).unwrap());
        assert!(!payload_write(&p, &tagged, &original));
    }

    #[test]
    fn wrapping_forwarder_requires_the_whole_body_in_order() {
        let read = |i| Operand::Read(Place::local(LocalId(i)));
        let mut f = Function {
            name: "arbitrary".into(),
            linkage: Linkage::Internal,
            params: (0..2)
                .map(|i| Param {
                    local: LocalId(i),
                    mode: Mode::Value,
                })
                .collect(),
            result: TypeId(0),
            locals: vec![
                Local {
                    name: String::new(),
                    ty: TypeId(0)
                };
                3
            ],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(
                    Place::local(LocalId(2)),
                    proverb_erase::Value::Prim(Op::Sub, Overflow::Wrapping, read(0), read(1)),
                ),
                Stmt::Return(read(2)),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
        };
        assert_eq!(wrapping_op(&f), Some(Op::Sub));
        f.params.swap(0, 1);
        assert_eq!(wrapping_op(&f), None);
        f.params.swap(0, 1);
        f.statements.push(Stmt::Assert(Operand::Bool(false)));
        f.statements[2] = Stmt::Block(vec![StmtId(3), StmtId(0), StmtId(1)]);
        assert_eq!(wrapping_op(&f), None);
        f.statements[2] = Stmt::Block(vec![StmtId(0), StmtId(1)]);
        f.statements[0] = Stmt::Assign(
            Place::local(LocalId(2)),
            proverb_erase::Value::Prim(Op::Sub, Overflow::Checked, read(0), read(1)),
        );
        assert_eq!(wrapping_op(&f), None);
    }
}
