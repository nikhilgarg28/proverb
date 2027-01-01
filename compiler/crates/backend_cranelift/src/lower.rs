use super::{Decl, Helper, Job, Kind, Shared};
use crate::abi::{self, Abi, Pass};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{self, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use proverb_codegen::native_layout::most_elements;
use proverb_codegen::{ASM_SLOT_BYTES, AsmFrame, AsmOperand, Binding, Result, wait};
use proverb_erase::*;
use std::collections::{HashMap, HashSet};

const MAX_INLINE_BYTES: u32 = 16;

/// The alignment of a frame, and so of any stack slot in it.
const FRAME_ALIGN: u32 = 16;

/// Read every chunk before returning the first write, including for
/// overlapping places. Cranelift's small-copy helpers can import libc
/// even for a five-byte record. Use exact-width, unaligned accesses so
/// a small copy never needs those imports or reads past the value.
fn inline_chunks<T>(bytes: u32, mut read: impl FnMut(ir::Type, i32) -> T) -> [Option<(T, i32)>; 5] {
    let mut offset = 0;
    let values = [types::I64, types::I64, types::I32, types::I16, types::I8].map(|ty| {
        if offset + ty.bytes() > bytes {
            return None;
        }
        let at = offset as i32;
        offset += ty.bytes();
        Some((read(ty, at), at))
    });
    debug_assert_eq!(offset, bytes);
    values
}

#[derive(Clone, Copy)]
struct Value {
    ty: TypeId,
    value: ir::Value,
}
struct Lower<'a, 'b> {
    b: FunctionBuilder<'b>,
    shared: &'a Shared<'a>,
    f: &'a Function,
    abi: &'a Abi,
    locals: Vec<ir::Value>,
    sret: Option<ir::Value>,
    refs: HashMap<cranelift_module::FuncId, ir::FuncRef>,
    loops: HashMap<usize, (ir::Block, ir::Block)>,
    breaks: HashSet<usize>,
    /// The address of the thread's `[base, top]`, from the function's start.
    scratch: Option<Variable>,
}
impl Lower<'_, '_> {
    fn scalar(&self, t: TypeId) -> Option<ir::Type> {
        abi::scalar(self.shared.p, t)
    }
    fn type_id(&self, t: Type) -> TypeId {
        self.shared.type_ids[&t]
    }
    /// The address of a value with no bytes.
    fn no_bytes(&mut self) -> ir::Value {
        let at = proverb_codegen::native_layout::no_bytes_address(self.shared.p);
        self.b.ins().iconst(types::I64, at.cast_signed())
    }
    fn stack(&mut self, t: TypeId) -> Result<ir::Value> {
        let layout = &self.shared.layouts[t.0];
        if layout.size == 0 {
            return Ok(self.no_bytes());
        }
        // A slot is aligned to no more than the frame. A value aligned to
        // more is placed inside a larger slot, by its address.
        let align = layout.align.max(8);
        let slack = align.saturating_sub(FRAME_ALIGN);
        let size = crate::layout::align(layout.size, 8)?
            .checked_add(slack)
            .ok_or("native layout overflow")?;
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size,
            align.min(FRAME_ALIGN).ilog2() as u8,
        ));
        let at = self.b.ins().stack_addr(types::I64, slot, 0);
        if slack == 0 {
            return Ok(at);
        }
        let up = self.b.ins().iadd_imm_s(at, i64::from(slack));
        Ok(self.b.ins().band_imm_s(up, -i64::from(align)))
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
        if size <= MAX_INLINE_BYTES {
            let flags = MemFlagsData::new();
            for (value, at) in inline_chunks(size, |ty, at| self.b.ins().load(ty, flags, src, at))
                .into_iter()
                .flatten()
            {
                self.b.ins().store(flags, value, dest, at);
            }
            return;
        }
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
        if bytes <= MAX_INLINE_BYTES {
            for (zero, at) in inline_chunks(bytes, |ty, _| self.b.ins().iconst(ty, 0))
                .into_iter()
                .flatten()
            {
                self.b.ins().store(MemFlagsData::new(), zero, ptr, at);
            }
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
    /// An asm block (`asm.exact`), which is a call: Cranelift has no
    /// assembler ([`AsmFrame`]).
    fn asm(&mut self, asm: &Asm) {
        let shape = AsmFrame::new(self.shared.p, self.shared.layouts, self.f, asm);
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            shape.bytes,
            3,
        ));
        let frame = self.b.ins().stack_addr(types::I64, slot, 0);
        let at = |i: usize| i as i32 * ASM_SLOT_BYTES as i32;
        for (i, r) in asm.registers.iter().enumerate() {
            let Some(p) = &r.input else { continue };
            let value = self.operand(&Operand::Read(p.clone())).value;
            let flags = MemFlagsData::new();
            self.b.ins().store(flags, value, frame, at(i));
        }
        // the memory at an address is used where it is
        let copies = || {
            (asm.memory.iter().zip(&shape.memory)).filter_map(|m| match m {
                (AsmMemory::Place { place, written, .. }, AsmOperand::Copied { slot, .. }) => {
                    Some((place, *written, slot))
                }
                _ => None,
            })
        };
        for m in asm.memory.iter().zip(&shape.memory) {
            if let (AsmMemory::Place { place, .. }, &AsmOperand::Home { at, .. }) = m {
                let (address, _) = self.place(place);
                let flags = MemFlagsData::new();
                self.b.ins().store(flags, address, frame, at as i32);
            }
        }
        for (place, _, slot) in copies() {
            let (address, _) = self.place(place);
            let copy = self.b.ins().iadd_imm_u(frame, i64::from(slot.at));
            self.copy(copy, address, slot.size);
        }
        let decl = self.shared.asm[&shape.symbol()].clone();
        self.raw_call(&decl, &[frame]);
        for (place, written, slot) in copies() {
            if written {
                let (address, _) = self.place(place);
                let copy = self.b.ins().iadd_imm_u(frame, i64::from(slot.at));
                self.copy(address, copy, slot.size);
            }
        }
        for (i, r) in asm.registers.iter().enumerate() {
            let Some(p) = &r.output else { continue };
            let flags = MemFlagsData::new();
            let value = self.b.ins().load(types::I64, flags, frame, at(i));
            let (address, ty) = self.place(p);
            self.store(address, Value { ty, value });
        }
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
    /// The type of the tag that the enum of type `ty` stores.
    fn tag(&self, ty: TypeId) -> types::Type {
        let Type::Enum(e) = self.shared.p.types[ty.0] else {
            unreachable!("verified enum")
        };
        types::Type::int(self.shared.p.tag_bits(e) as u16).expect("verified tag")
    }
    /// The variant of the enum of type `ty` at `ptr`, as wide as its tag, or
    /// an `i32` if it has none.
    fn variant(&mut self, ptr: ir::Value, ty: TypeId) -> ir::Value {
        let flags = MemFlagsData::new();
        let Some(null) = self.shared.layouts[ty.0].null else {
            let tag = self.tag(ty);
            return self.b.ins().load(tag, flags, ptr, 0);
        };
        let pointer = self.b.ins().load(types::I64, flags, ptr, 0);
        let is_null = self.b.ins().icmp_imm_u(IntCC::Equal, pointer, 0);
        let (null, full) = (null as i64, 1 - null as i64);
        let null = self.b.ins().iconst(types::I32, null);
        let full = self.b.ins().iconst(types::I32, full);
        self.b.ins().select(is_null, null, full)
    }
    /// The address of a place and its type.
    fn place(&mut self, place: &Place) -> (ir::Value, TypeId) {
        let (mut base, mut ty) = match place.root {
            Root::Static(id) => (self.static_address(id), self.shared.p.statics[id].ty),
            Root::Local(l) => (self.locals[l.0], self.f.locals[l.0].ty),
        };
        for &proj in &place.path {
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
                // the first field of the struct that the enum is in C
                Proj::Tag => (base, self.shared.p.project(ty, proj).unwrap()),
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
    /// Where this thread keeps its slots, as the address of its `[base, top]`.
    fn slot_stack(&mut self) -> ir::Value {
        if let Some(state) = self.scratch {
            return self.b.use_var(state);
        }
        let bytes = proverb_erase::SLOT_STACK_BYTES.cast_signed();
        let bytes = self.b.ins().iconst(types::I64, bytes);
        self.helper(Helper::Scratch, &[bytes])
    }
    fn helper(&mut self, helper: Helper, args: &[ir::Value]) -> ir::Value {
        let shared = self.shared;
        let helpers = shared.helpers.as_ref();
        let decl = helpers.expect("declared for this program").get(helper);
        self.raw_call(decl, args)[0]
    }
    fn static_address(&mut self, id: usize) -> ir::Value {
        match self.shared.statics.get(id) {
            Some(&(id, colocated)) => self.data_address(id, colocated),
            None => self.no_bytes(),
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
                let (address, ty) = self.place(&place);
                let v = self.load(address, ty).value;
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
            Type::Slice(t) | Type::Pointer(t) => (
                self.b.ins().load(types::I64, MemFlagsData::new(), base, 0),
                t,
            ),
            _ => unreachable!(),
        };
        let stride = self.shared.layouts[t.0].size;
        if stride == 0 {
            return (self.no_bytes(), t);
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
        let decl = &self.shared.wide_div_rem.as_ref().unwrap()[idx];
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
        let n = match self.b.func.dfg.value_type(n) {
            types::I64 => n,
            // A 128-bit count past 64 bits is past every width: it shifts
            // like `bits`.
            types::I128 => {
                let wide =
                    self.b
                        .ins()
                        .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, n, i64::from(bits));
                let low = self.b.ins().ireduce(types::I64, n);
                let all = self.b.ins().iconst(types::I64, i64::from(bits));
                self.b.ins().select(wide, all, low)
            }
            _ => self.b.ins().uextend(types::I64, n),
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
                let ty = self.type_id(f.pointer_type());
                let r = self.reference(self.shared.functions.get(id).unwrap());
                Value {
                    ty,
                    value: self.b.ins().func_addr(types::I64, r),
                }
            }
            Operand::ForeignFn(id) => {
                let r = self.reference(&self.shared.foreign[&id]);
                Value {
                    ty: self.type_id(Type::ForeignFn),
                    value: self.b.ins().func_addr(types::I64, r),
                }
            }
            Operand::Address(_) => unreachable!("only the value of a static has it"),
            Operand::Read(ref p) => {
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
            Operand::IsPointer(t) => Value {
                ty: self.type_id(Type::Bool),
                value: self
                    .b
                    .ins()
                    .iconst(types::I8, i64::from(self.shared.p.is_pointer(t))),
            },
            Operand::Unit => Value {
                ty: self.type_id(Type::Unit),
                value: self.b.ins().iconst(types::I64, 0),
            },
            Operand::SizeOf(t) | Operand::AlignOf(t) | Operand::OffsetOf(t, _) => {
                let l = &self.shared.layouts[t.0];
                let n = match *o {
                    Operand::SizeOf(_) => l.size,
                    Operand::OffsetOf(_, i) => l.fields[i],
                    _ => l.align,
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
        if let Some(fputs) = &self.shared.fputs {
            let addr = self.data_address(self.shared.messages[message].0, true);
            let stderr = self.data_address(self.shared.stderr.unwrap(), false);
            let stream = self
                .b
                .ins()
                .load(types::I64, MemFlagsData::new(), stderr, 0);
            self.raw_call(fputs, &[addr, stream]);
            self.raw_call(&self.shared.abort, &[]);
        } else {
            let payload = self.b.ins().iconst(types::I64, message as i64);
            self.raw_call(&self.shared.abort, &[payload]);
        }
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
        self.call_with(&decl.abi, result, values, |l, args| l.raw_call(decl, args))
    }
    /// The function at an address.
    fn call_address(
        &mut self,
        address: ir::Value,
        abi: Abi,
        result: TypeId,
        values: &[Value],
    ) -> Result<Value> {
        let sig = self.b.func.import_signature(abi.sig.clone());
        self.call_with(&abi, result, values, |l, args| {
            let call = l.b.ins().call_indirect(sig, address, args);
            l.b.inst_results(call).to_vec()
        })
    }
    fn call_with(
        &mut self,
        abi: &Abi,
        result: TypeId,
        values: &[Value],
        call: impl FnOnce(&mut Self, &[ir::Value]) -> Vec<ir::Value>,
    ) -> Result<Value> {
        let mut args = Vec::new();
        let out = if abi.sret {
            Some(self.stack(result)?)
        } else {
            None
        };
        if let Some(ptr) = out {
            args.push(ptr);
        }
        for (value, pass) in values.iter().zip(&abi.args) {
            match pass {
                Pass::Scalar(_) | Pass::Pointer => args.push(value.value),
                Pass::Chunks { count, skipped } => {
                    for _ in 0..*skipped {
                        args.push(self.b.ins().iconst(types::I64, 0));
                    }
                    args.extend(self.chunks(*value, *count)?);
                }
                Pass::ForeignSlice => args.extend(self.foreign_parts(*value)),
                Pass::Stack | Pass::Copy => args.push(self.padded(*value)?),
                Pass::Void => (),
            }
        }
        let returned = call(self, &args);
        let value = match abi.result {
            Pass::Pointer => self.load(out.unwrap(), result),
            Pass::Scalar(_) => Value {
                ty: result,
                value: returned[0],
            },
            Pass::Void => Value {
                ty: result,
                value: self.b.ins().iconst(types::I64, 0),
            },
            Pass::Chunks { .. } => {
                let ptr = self.stack(result)?;
                for (i, value) in returned.iter().enumerate() {
                    self.b
                        .ins()
                        .store(MemFlagsData::new(), *value, ptr, (i * 8) as i32);
                }
                self.load(ptr, result)
            }
            Pass::ForeignSlice => {
                let ptr = self.stack(result)?;
                self.foreign_slice(ptr, result, returned[0], returned[1]);
                self.load(ptr, result)
            }
            Pass::Stack | Pass::Copy => unreachable!(),
        };
        Ok(value)
    }
    /// The address and the length by which C knows a slice.
    fn foreign_parts(&mut self, slice: Value) -> [ir::Value; 2] {
        let (flags, ptr) = (MemFlagsData::new(), slice.value);
        let elements = self.b.ins().load(types::I64, flags, ptr, 0);
        let elements = self.not_null(slice.ty, elements);
        [elements, self.b.ins().load(types::I64, flags, ptr, 8)]
    }
    /// The elements of a slice that is empty where they are null: neither side
    /// of a foreign call sees null (`foreign.borrow.empty`).
    fn not_null(&mut self, slice: TypeId, elements: ir::Value) -> ir::Value {
        let Type::Slice(element) = self.shared.p.types[slice.0] else {
            unreachable!()
        };
        let align = i64::from(self.shared.layouts[element.0].align);
        let aligned = self.b.ins().iconst(types::I64, align);
        self.b.ins().select(elements, elements, aligned)
    }
    /// What C sees of a value (`Program::c_value`), which starts at the
    /// value's address.
    fn as_c(&mut self, value: Value) -> Value {
        match self.shared.p.c_value(value.ty) {
            (path, seen) if !path.is_empty() => self.load(value.value, seen),
            _ => value,
        }
    }
    fn return_(&mut self, value: Value) -> Result<()> {
        let returned = match self.abi.result {
            Pass::Scalar(_) => vec![value.value],
            Pass::Pointer => {
                self.store(self.sret.unwrap(), value);
                vec![]
            }
            Pass::Chunks { count, .. } => self.chunks(value, count)?,
            Pass::Void => vec![],
            Pass::ForeignSlice => self.foreign_parts(value).to_vec(),
            Pass::Stack | Pass::Copy => unreachable!(),
        };
        self.b.ins().return_(&returned);
        Ok(())
    }
    /// The slice that C passes as an address and a length. C may pass null for
    /// an empty one (`foreign.borrow.empty`), and no Proverb pointer is null.
    /// One with more bytes than an object can have stops here.
    fn foreign_slice(&mut self, slice: ir::Value, ty: TypeId, elements: ir::Value, len: ir::Value) {
        if let Some(most) = most_elements(self.shared.p, self.shared.layouts, ty) {
            let most = self.b.ins().iconst(types::I64, most);
            let fits = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, len, most);
            self.require(fits, 15);
        }
        let elements = self.not_null(ty, elements);
        self.b.ins().store(MemFlagsData::new(), elements, slice, 0);
        self.b.ins().store(MemFlagsData::new(), len, slice, 8);
    }
    fn arguments(&mut self) -> Vec<Value> {
        self.f
            .params
            .iter()
            .map(|a| {
                let ty = self.f.locals[a.local.0].ty;
                if a.mode == Mode::Value {
                    self.load(self.locals[a.local.0], ty)
                } else {
                    Value {
                        ty,
                        value: self.locals[a.local.0],
                    }
                }
            })
            .collect()
    }
    fn call_args(&mut self, args: &[Arg]) -> Vec<Value> {
        args.iter()
            .map(|a| match a {
                Arg::Value(o) => self.operand(o),
                Arg::Moved(p) => self.operand(&Operand::Read(p.clone())),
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
                if count != 0 && stride != 0 {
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
                let ptr = self.stack(expected)?;
                self.b.ins().store(MemFlagsData::new(), base, ptr, 0);
                self.b.ins().store(MemFlagsData::new(), len, ptr, 8);
                Value {
                    ty: expected,
                    value: ptr,
                }
            }
            proverb_erase::Value::SliceData(p) => {
                let (ptr, _) = self.place(p);
                Value {
                    ty: expected,
                    value: self.b.ins().load(types::I64, MemFlagsData::new(), ptr, 0),
                }
            }
            proverb_erase::Value::Len(p, _) => {
                let (ptr, ty) = self.place(p);
                let value = match self.shared.p.types[ty.0] {
                    Type::Array(_, n) => self.b.ins().iconst(types::I64, n as i64),
                    Type::Slice(_) => self.b.ins().load(types::I64, MemFlagsData::new(), ptr, 8),
                    _ => unreachable!(),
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
            proverb_erase::Value::CharConversion(o)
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
                let values = args
                    .iter()
                    .map(|a| match a {
                        Arg::Value(o) => self.operand(o),
                        Arg::Moved(p) => self.operand(&Operand::Read(p.clone())),
                        Arg::Shared(p) | Arg::Mutable(p) => {
                            let (value, ty) = self.place(p);
                            Value { ty, value }
                        }
                    })
                    .collect::<Vec<_>>();
                self.call(
                    self.shared.functions.get(*id).unwrap(),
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
                // a union stores no tag (`types.union`), and the zeroed
                // pointer of a nullable enum is already null
                if !self.shared.p.enums[*e].untagged && self.shared.layouts[ty.0].null.is_none() {
                    let bits = self.tag(ty);
                    let tag = self
                        .b
                        .ins()
                        .iconst(bits, self.shared.p.tag_value(*e, *variant) as i64);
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
                let ptr = self.load(self.locals[l.0], self.f.locals[l.0].ty);
                let Type::Pointer(t) = self.shared.p.types[ptr.ty.0] else {
                    unreachable!()
                };
                self.load(ptr.value, t)
            }
            proverb_erase::Value::PointerAddress(o) => Value {
                ty: expected,
                value: self.operand(o).value,
            },
            proverb_erase::Value::PointerCast(o, ty) => Value {
                ty: *ty,
                value: self.operand(o).value,
            },
            proverb_erase::Value::Slot(size, align) => {
                let size = self.operand(size).value;
                let align = self.operand(align).value;
                let state = self.slot_stack();
                let base = (self.b.ins()).load(types::I64, MemFlagsData::new(), state, 0);
                let mark = (self.b.ins()).load(types::I64, MemFlagsData::new(), state, 8);
                // Aligned by its address, whatever the base is aligned to.
                let bump = self.b.ins().iadd(base, mark);
                let bump = self.b.ins().iadd(bump, align);
                let bump = self.b.ins().iadd_imm_s(bump, -1);
                let mask = self.b.ins().ineg(align);
                let place = self.b.ins().band(bump, mask);
                let at = self.b.ins().isub(place, base);
                let bytes = proverb_erase::SLOT_STACK_BYTES as i64;
                let past = self
                    .b
                    .ins()
                    .icmp_imm_u(IntCC::UnsignedGreaterThan, at, bytes);
                let limit = self.b.ins().iconst(types::I64, bytes);
                let room = self.b.ins().isub(limit, at);
                let over = self.b.ins().icmp(IntCC::UnsignedGreaterThan, size, room);
                let bad = self.b.ins().bor(past, over);
                let ok = self.b.ins().bxor_imm_u(bad, 1);
                self.require(ok, 14);
                let end = self.b.ins().iadd(at, size);
                self.b.ins().store(MemFlagsData::new(), end, state, 8);
                Value {
                    ty: expected,
                    value: place,
                }
            }
            proverb_erase::Value::IsNull(o) => {
                let p = self.operand(o).value;
                Value {
                    ty: expected,
                    value: self.b.ins().icmp_imm_s(IntCC::Equal, p, 0),
                }
            }
            // a pointer is its address
            proverb_erase::Value::AddressPointer(o) => {
                Value {
                    ty: expected,
                    value: self.operand(o).value,
                }
            }
            proverb_erase::Value::TryAlloc(size, align) => {
                let aligned_alloc = self.shared.aligned_alloc.as_ref();
                let aligned_alloc = aligned_alloc.expect("declared for an allocation");
                let size = self.operand(size).value;
                let align = self.operand(align).value;
                let word = self.b.ins().iconst(types::I64, 8);
                let align = self.b.ins().umax(align, word);
                let mask = self.b.ins().iadd_imm_s(align, -1);
                let sum = self.b.ins().iadd(size, mask);
                let keep = self.b.ins().bnot(mask);
                let n = self.b.ins().band(sum, keep);
                // Rounding a positive byte count past usize::MAX gives zero.
                let fits = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, n, 0);
                let alloc = self.b.create_block();
                let done = self.b.create_block();
                let ptr = self.b.append_block_param(done, types::I64);
                let null = self.b.ins().iconst(types::I64, 0);
                self.b.ins().brif(fits, alloc, &[], done, &[null.into()]);
                self.b.switch_to_block(alloc);
                let p = self.raw_call(aligned_alloc, &[align, n])[0];
                self.b.ins().jump(done, &[p.into()]);
                self.b.switch_to_block(done);
                Value {
                    ty: expected,
                    value: ptr,
                }
            }
            proverb_erase::Value::StartThread(run, arg) => {
                let run = self.operand(run).value;
                let arg = self.operand(arg).value;
                Value {
                    ty: expected,
                    value: self.helper(Helper::Start, &[run, arg]),
                }
            }
            proverb_erase::Value::JoinThread(thread) => {
                let thread = self.operand(thread).value;
                Value {
                    ty: expected,
                    value: self.helper(Helper::Join, &[thread]),
                }
            }
            proverb_erase::Value::EmptyPtr => Value {
                ty: expected,
                value: self.no_bytes(),
            },
            proverb_erase::Value::NullPtr => Value {
                ty: expected,
                value: self.b.ins().iconst(types::I64, 0),
            },
            proverb_erase::Value::SlotMark => {
                let state = self.slot_stack();
                Value {
                    // the host's `usize`: this backend builds for the host
                    ty: self.type_id(self.shared.p.usize_type()),
                    value: (self.b.ins()).load(types::I64, MemFlagsData::new(), state, 8),
                }
            }
            proverb_erase::Value::PointerClear(p, mask) => {
                let p = self.operand(p).value;
                let mask = self.operand(mask).value;
                let keep = self.b.ins().bnot(mask);
                Value {
                    ty: expected,
                    value: self.b.ins().band(p, keep),
                }
            }
            proverb_erase::Value::PointerTag(base, bytes)
            | proverb_erase::Value::Offset(base, bytes) => {
                let base = self.operand(base).value;
                let bytes = self.operand(bytes).value;
                Value {
                    ty: expected,
                    value: self.b.ins().iadd(base, bytes),
                }
            }
        })
    }
    /// Store the value that an atomic step found.
    fn store_old(&mut self, old: &Option<Place>, ty: TypeId, value: ir::Value) {
        if let Some(old) = old {
            let (to, _) = self.place(old);
            self.store(to, Value { ty, value });
        }
    }
    /// Sleep at an address while it holds `old`, or wake those that do.
    fn wait(&mut self, step: wait::Step, at: &Operand, old: Option<&Operand>) {
        let at = self.operand(at).value;
        let old = old.map(|old| {
            let old = self.operand(old).value;
            self.b.ins().uextend(types::I64, old)
        });
        let call = wait::call(self.shared.convention, step);
        let args: Vec<_> = (call.args.iter())
            .map(|arg| match arg {
                wait::Arg::At => at,
                wait::Arg::Old => old.expect("a wait names the value"),
                wait::Arg::Number(n) => self.b.ins().iconst(types::I64, i64::from(*n)),
            })
            .collect();
        let shared = self.shared;
        self.raw_call(&shared.waits[call.function], &args);
    }
    /// Return whether control can reach the following statement.
    fn stmt(&mut self, id: StmtId) -> Result<bool> {
        match &self.f.statements[id.0] {
            Stmt::Free(o) => {
                let free = self.shared.free.as_ref().expect("declared for a release");
                let p = self.operand(o).value;
                self.raw_call(free, &[p]);
            }
            Stmt::Wait(at, old) => self.wait(wait::Step::Wait, at, Some(old)),
            Stmt::Wake { at, all } => self.wait(wait::Step::Wake { all: *all }, at, None),
            Stmt::SlotRelease(mark) => {
                let mark = self.operand(mark).value;
                let state = self.slot_stack();
                self.b.ins().store(MemFlagsData::new(), mark, state, 8);
            }
            Stmt::CopyBytes(dst, src, n) => {
                let dst = self.operand(dst).value;
                let src = self.operand(src).value;
                let n = self.operand(n).value;
                // A zero-sized generic value has an address of no object.
                // libc memcpy requires valid pointers even for length zero.
                let copy = self.b.create_block();
                let done = self.b.create_block();
                self.b.ins().brif(n, copy, &[], done, &[]);
                self.b.switch_to_block(copy);
                self.b.call_memcpy(self.shared.target, dst, src, n);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Stmt::MoveBytes(dst, src, n) => {
                let dst = self.operand(dst).value;
                let src = self.operand(src).value;
                let n = self.operand(n).value;
                // As for `CopyBytes`: libc requires valid pointers at length zero.
                let copy = self.b.create_block();
                let done = self.b.create_block();
                self.b.ins().brif(n, copy, &[], done, &[]);
                self.b.switch_to_block(copy);
                self.b.call_memmove(self.shared.target, dst, src, n);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            // Cranelift's atomic steps are all sequentially consistent, which
            // is every order's step or a stronger one.
            Stmt::Fence(_) => {
                self.b.ins().fence();
            }
            Stmt::Atomic {
                op, old, at, value, ..
            } => {
                let value = value.as_ref().map(|v| self.operand(v).value);
                let (ptr, ty) = self.place(at);
                let flags = MemFlagsData::new();
                let Some(value) = value else {
                    let t = self.scalar(ty).ok_or("an atomic step on a wide value")?;
                    let found = self.b.ins().atomic_load(t, flags, ptr);
                    self.store_old(old, ty, found);
                    return Ok(true);
                };
                let signed = matches!(
                    self.shared.p.types[ty.0],
                    Type::Integer { signed: true, .. }
                );
                use ir::AtomicRmwOp as R;
                let rmw = match op {
                    AtomicOp::Store => {
                        self.b.ins().atomic_store(flags, value, ptr);
                        return Ok(true);
                    }
                    AtomicOp::Swap => R::Xchg,
                    AtomicOp::Add => R::Add,
                    AtomicOp::Sub => R::Sub,
                    AtomicOp::And => R::And,
                    AtomicOp::Or => R::Or,
                    AtomicOp::Xor => R::Xor,
                    AtomicOp::Min if signed => R::Smin,
                    AtomicOp::Min => R::Umin,
                    AtomicOp::Max if signed => R::Smax,
                    AtomicOp::Max => R::Umax,
                    AtomicOp::Load | AtomicOp::CompareExchange | AtomicOp::Fence => {
                        return Err("an atomic step with a value it doesn't take".into());
                    }
                };
                let t = self.scalar(ty).ok_or("an atomic step on a wide value")?;
                let found = self.b.ins().atomic_rmw(t, flags, rmw, ptr, value);
                self.store_old(old, ty, found);
            }
            Stmt::CompareExchange {
                done,
                old,
                at,
                expected,
                new,
                ..
            } => {
                let expected = self.operand(expected).value;
                let new = self.operand(new).value;
                let (ptr, ty) = self.place(at);
                let flags = MemFlagsData::new();
                let found = self.b.ins().atomic_cas(flags, ptr, expected, new);
                let same = self.b.ins().icmp(IntCC::Equal, found, expected);
                let (to, bool) = self.place(done);
                self.store(
                    to,
                    Value {
                        ty: bool,
                        value: same,
                    },
                );
                self.store_old(&Some(old.clone()), ty, found);
            }
            Stmt::SetBytes(dst, b, n) => {
                let dst = self.operand(dst).value;
                let b = self.operand(b).value;
                let n = self.operand(n).value;
                let set = self.b.create_block();
                let done = self.b.create_block();
                self.b.ins().brif(n, set, &[], done, &[]);
                self.b.switch_to_block(set);
                self.b.call_memset(self.shared.target, dst, b, n);
                self.b.ins().jump(done, &[]);
                self.b.switch_to_block(done);
            }
            Stmt::Block(ss) => {
                for &s in ss {
                    if !self.stmt(s)? {
                        return Ok(false);
                    }
                }
            }
            Stmt::Assign(p, v) => {
                let value = self.value(v, self.place_type(p))?;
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
                let tag = self.variant(saved, ty);
                let join = self.b.create_block();
                let invalid = self.b.create_block();
                let blocks = arms
                    .iter()
                    .map(|_| self.b.create_block())
                    .collect::<Vec<_>>();
                let mut switch = Switch::new();
                for (arm, block) in arms.iter().zip(&blocks) {
                    let Type::Enum(e) = self.shared.p.types[ty.0] else {
                        unreachable!("verified enum")
                    };
                    switch.set_entry(u128::from(self.shared.p.tag_value(e, arm.variant)), *block);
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
                                    self.no_bytes()
                                } else {
                                    ptr
                                },
                            }
                        } else {
                            self.load(ptr, field)
                        };
                        self.store(self.locals[l.0], value);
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
            Stmt::Asm(asm) => self.asm(asm),
            Stmt::Abort => {
                self.abort(4);
                return Ok(false);
            }
            Stmt::Start(_) | Stmt::End(_) => (),
            Stmt::Assert(o) => {
                let value = self.operand(o);
                self.require(value.value, 3);
            }
            Stmt::Store(l, o) => {
                let ptr = self.load(self.locals[l.0], self.f.locals[l.0].ty).value;
                let value = self.operand(o);
                self.store(ptr, value);
            }
        }
        Ok(true)
    }
    /// What C gives for these parameters, as a value of the result's type. C
    /// takes and gives the part of a value that it sees.
    fn foreign_call(
        &mut self,
        args: &[Value],
        call: impl FnOnce(&mut Self, TypeId, &[Value]) -> Result<Value>,
    ) -> Result<Value> {
        let p = self.shared.p;
        let args = args
            .iter()
            .zip(self.f.c_params())
            .map(|(&arg, param)| match param.mode {
                Mode::Value => self.as_c(arg),
                _ => arg,
            })
            .collect::<Vec<_>>();
        let (path, seen) = p.c_value(self.f.result);
        let value = call(self, seen, &args)?;
        if path.is_empty() {
            return Ok(value);
        }
        let ptr = self.stack(self.f.result)?;
        self.store(ptr, value);
        Ok(self.load(ptr, self.f.result))
    }
    fn trusted(&mut self, id: usize) -> Result<()> {
        let args = self.arguments();
        if self.f.through().is_some() {
            let abi = Abi::c(self.shared.p, self.f, self.shared.layouts)?;
            let value = self.foreign_call(&args[1..], |l, result, values| {
                l.call_address(args[0].value, abi, result, values)
            })?;
            return self.return_(value);
        }
        let value = match &self.shared.bindings[&self.f.name] {
            Binding::AllocU32 => {
                let size = self.b.ins().iconst(types::I64, 4);
                let ptr = self.raw_call(&self.shared.imports[&id], &[size])[0];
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
            Binding::AlignedAlloc => {
                // C11 takes only a nonzero multiple of the alignment as the
                // size, and macOS only an alignment of a pointer or more. Any
                // block of at least the size and alignment asked for meets the
                // contract.
                let word = self.b.ins().iconst(types::I64, 8);
                let align = self.b.ins().umax(args[0].value, word);
                let one = self.b.ins().iconst(types::I64, 1);
                let zero = self.b.ins().icmp_imm_u(IntCC::Equal, args[1].value, 0);
                let n = self.b.ins().select(zero, one, args[1].value);
                let mask = self.b.ins().iadd_imm_s(align, -1);
                let (sum, over) = self.b.ins().uadd_overflow(n, mask);
                let fits = self.b.ins().icmp_imm_u(IntCC::Equal, over, 0);
                self.require(fits, 5);
                let keep = self.b.ins().bnot(mask);
                let size = self.b.ins().band(sum, keep);
                let ptr = self.raw_call(&self.shared.imports[&id], &[align, size])[0];
                let present = self.b.ins().icmp_imm_s(IntCC::NotEqual, ptr, 0);
                self.require(present, 5);
                Value {
                    ty: self.f.result,
                    value: ptr,
                }
            }
            Binding::Free => {
                self.raw_call(&self.shared.imports[&id], &[args[0].value]);
                self.operand(&Operand::Unit)
            }
            Binding::External(_) => {
                let shared = self.shared;
                let decl = &shared.imports[&id];
                self.foreign_call(&args, |l, result, values| l.call(decl, result, values))?
            }
        };
        self.return_(value)
    }
}
pub(super) fn function(func: &mut ir::Function, shared: &Shared<'_>, job: &Job) -> Result<()> {
    let id = match job.kind {
        Kind::Core(id)
        | Kind::Trusted(id)
        | Kind::Export(id)
        | Kind::Entry(id)
        | Kind::Report(id) => id,
        Kind::Helper(helper) => return super::helpers::define(func, shared, helper),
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
        locals: Vec::new(),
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
        scratch: None,
    };
    if !matches!(job.kind, Kind::Entry(_) | Kind::Report(_)) {
        for l in &f.locals {
            let ptr = lower.stack(l.ty)?;
            lower.locals.push(ptr);
        }
    }
    let mut next = usize::from(job.decl.abi.sret);
    for (a, pass) in f.params.iter().zip(&job.decl.abi.args) {
        if matches!(pass, Pass::Void) {
            continue;
        }
        let ptr = lower.locals[a.local.0];
        let ty = f.locals[a.local.0].ty;
        if matches!(pass, Pass::ForeignSlice) {
            lower.foreign_slice(ptr, ty, params[next], params[next + 1]);
            next += 2;
            continue;
        }
        if a.mode != Mode::Value {
            lower.locals[a.local.0] = params[next];
            next += 1;
            continue;
        }
        match pass {
            Pass::Scalar(_) => {
                // what C sees of a value starts at the value's address
                let ty = if matches!(job.kind, Kind::Export(_)) {
                    shared.p.c_value(ty).1
                } else {
                    ty
                };
                lower.store(
                    ptr,
                    Value {
                        ty,
                        value: params[next],
                    },
                );
                next += 1;
            }
            Pass::Pointer | Pass::Copy | Pass::Stack => {
                lower.copy(ptr, params[next], shared.layouts[ty.0].size);
                next += 1;
            }
            Pass::Chunks { count, skipped } => {
                next += skipped;
                for i in 0..*count {
                    lower
                        .b
                        .ins()
                        .store(MemFlagsData::new(), params[next + i], ptr, (i * 8) as i32);
                }
                next += count;
            }
            Pass::Void | Pass::ForeignSlice => unreachable!(),
        }
    }
    match job.kind {
        Kind::Core(_) => {
            if f.uses_slot_stack() {
                let state = lower.slot_stack();
                let scratch = lower.b.declare_var(types::I64);
                lower.b.def_var(scratch, state);
                lower.scratch = Some(scratch);
            }
            if lower.stmt(f.body.unwrap())? {
                lower.abort(7);
            }
        }
        Kind::Trusted(id) => lower.trusted(id)?,
        Kind::Report(id) => {
            let result = lower.call(shared.functions.get(id).unwrap(), f.result, &[])?;
            let failed = lower
                .b
                .ins()
                .load(types::I32, MemFlagsData::new(), result.value, 0);
            let code = lower
                .b
                .ins()
                .load(types::I32, MemFlagsData::new(), result.value, 4);
            let failed = lower.b.ins().uextend(types::I64, failed);
            let code = lower.b.ins().uextend(types::I64, code);
            let high = lower.b.ins().ishl_imm_u(code, 32);
            let word = lower.b.ins().bor(failed, high);
            lower.b.ins().return_(&[word]);
        }
        Kind::Entry(id) => {
            let value = lower.call(shared.functions.get(id).unwrap(), f.result, &[])?;
            let status = if shared.p.types[f.result.0] == Type::Unit {
                lower.b.ins().iconst(types::I32, 0)
            } else {
                let mask = lower.b.ins().iconst(types::I32, 255);
                lower.b.ins().band(value.value, mask)
            };
            lower.b.ins().return_(&[status]);
        }
        Kind::Helper(_) => unreachable!("defined above"),
        Kind::Export(id) => {
            let args = lower.arguments();
            let value = lower.call(shared.functions.get(id).unwrap(), f.result, &args)?;
            let value = lower.as_c(value);
            lower.return_(value)?;
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize(shared.target);
    Ok(())
}

#[cfg(test)]
mod inline_tests {
    use super::*;

    #[test]
    fn exact_width_reads_precede_writes_in_both_directions() {
        for bytes in 0..=MAX_INLINE_BYTES {
            for (src, dst) in [(0, 1), (1, 0), (0, 0)] {
                let mut data: Vec<u8> = (0..=MAX_INLINE_BYTES as u8).collect();
                let mut expected = data.clone();
                expected.copy_within(src..src + bytes as usize, dst);
                let mut copied = 0;
                for (chunk, at) in inline_chunks(bytes, |ty, at| {
                    let start = src + at as usize;
                    data[start..start + ty.bytes() as usize].to_vec()
                })
                .into_iter()
                .flatten()
                {
                    let start = dst + at as usize;
                    data[start..start + chunk.len()].copy_from_slice(&chunk);
                    copied += chunk.len();
                }
                assert_eq!(copied, bytes as usize);
                assert_eq!(data, expected);
            }
        }
    }
}
