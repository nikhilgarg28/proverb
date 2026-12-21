//! One path through immutable, checked Core. Decide each rewrite before
//! lowering the statement, using existing slot numbers as value names.
//! No mutable term store, checker, unfolding or proof construction.
use super::super::Planning;
use super::*;
use crate::relations::{Order, add, decide};
use Bound::{Literal, Local};
use c::{ArithOp, Intrinsic, OpMode};

#[derive(Default, Clone)]
pub(super) struct Path {
    facts: Vec<Order>,
    test: Option<(LocalId, Option<bool>, Option<Order>)>,
    // After a possible input write or a merge a logical input name may
    // denote a different snapshot. Listed variables are fresh on arrival.
    pub(super) entry_snapshot: bool,
    // A private, fixed array element whose value is still in a local.
    cell: Option<(LocalId, Bound, LocalId)>,
}

impl Path {
    pub(super) fn add(&mut self, fact: Order) {
        add(&mut self.facts, fact)
    }
    pub(super) fn kill(&mut self, d: LocalId) {
        self.test = None;
        self.facts
            .retain(|Order(a, _, b)| *a != Local(d) && *b != Local(d));
        if self
            .cell
            .is_some_and(|(a, i, v)| a == d || i == Local(d) || v == d)
        {
            self.cell = None
        }
    }
    fn copy(&mut self, src: LocalId, d: LocalId) {
        let rename = |x| if x == Local(src) { Local(d) } else { x };
        for i in 0..self.facts.len() {
            let Order(a, s, b) = self.facts[i];
            if a == Local(src) || b == Local(src) {
                self.add(Order(rename(a), s, rename(b)))
            }
        }
    }
}

pub(super) fn comparison(op: c::CmpOp) -> Op {
    match op {
        c::CmpOp::Eq => Op::Eq,
        c::CmpOp::Ne => Op::Ne,
        c::CmpOp::Lt => Op::Lt,
        c::CmpOp::Le => Op::Le,
        c::CmpOp::Gt => Op::Gt,
        c::CmpOp::Ge => Op::Ge,
    }
}

fn relation(op: Op, x: Bound, y: Bound) -> Option<Order> {
    match op {
        Op::Lt | Op::Le => Some(Order(x, op == Op::Lt, y)),
        Op::Gt | Op::Ge => Some(Order(y, op == Op::Gt, x)),
        _ => None,
    }
}

impl Fx<'_, '_> {
    // Entry relations can be reused at *every* arrival only if the
    // original input slots never change. Scan once per eligible body.
    // A possible reborrow or indirect mutation cancels the entire set.
    pub(super) fn stable_inputs(&mut self, body: &c::Stmt) {
        if self.planning() < Planning::Semantic || self.path.facts.is_empty() {
            return;
        }
        let Some(sig) = self.orders.sig else { return };
        let input = |x: &str| sig.params.iter().any(|(n, _)| n == x);
        let mut safe = true;
        let mut arrivals = false;
        c::erase::statements(body, |s, _| {
            use c::Stmt::*;
            if !safe {
                return;
            }
            match s {
                Join { .. } | Loop { .. } => arrivals = true,
                Assign {
                    p: c::Place::Loc { x },
                    r,
                    ..
                } if !input(x) => match r {
                    c::RVal::Call { args, .. } | c::RVal::CallPtr { args, .. } => {
                        safe = args.iter().all(|a| {
                            matches!(a, CArg::Val { .. } | CArg::Shr { .. } | CArg::Shrs { .. })
                        });
                    }
                    c::RVal::Replace { .. } => safe = false,
                    _ => (),
                },
                EndE { x, .. }
                | Clear {
                    p: c::Place::Loc { x },
                    ..
                }
                | Var { x, .. } => safe = !input(x),
                LetE { .. }
                | Bind { .. }
                | Case { .. }
                | Jump { .. }
                | Continue { .. }
                | Break { .. }
                | Ret { .. }
                | RetPlaces { .. }
                | Absurd { .. } => (),
                _ => safe = false,
            }
        });
        if safe && arrivals {
            self.stable = self.path.facts.clone()
        }
    }

    pub(super) fn arrive(&mut self) {
        self.path = Path::default();
        self.path.facts.clone_from(&self.stable);
        self.path.entry_snapshot = !self.stable.is_empty();
    }

    pub(super) fn planning(&self) -> Planning {
        if self.orders.sig.is_some() {
            self.cx.planning
        } else {
            Planning::Reference
        }
    }
    fn slot(&self, p: &c::Place) -> Option<(LocalId, &Ty)> {
        let c::Place::Loc { x } = p else { return None };
        let Bind::Place(p, t) = self.names.get(x)? else {
            return None;
        };
        let id = p.as_local()?;
        // Exclude aliases created by a hold and indirect inputs.
        if self.locals[id.0].name != *x
            || self
                .orders
                .sig?
                .params
                .iter()
                .any(|(n, (m, _))| n == x && *m != CMode::Val)
        {
            return None;
        }
        Some((id, t))
    }
    fn unsigned(&self, o: &c::Operand) -> Option<Bound> {
        match o {
            c::Operand::Copy { p } | c::Operand::Move { p } => {
                let (
                    l,
                    Ty::Int {
                        signed: false,
                        width: 8 | 16 | 32 | 64,
                        ..
                    },
                ) = self.slot(p)?
                else {
                    return None;
                };
                Some(Local(l))
            }
            c::Operand::Const {
                c:
                    Const::Int {
                        signed: false,
                        value,
                        ..
                    },
            } => Some(Literal(value.to_u128()?.try_into().ok()?)),
            _ => None,
        }
    }
    fn unsigned_width(&self, l: LocalId) -> Option<u32> {
        match self.types[self.locals[l.0].ty.0] {
            RTy::Int {
                bits,
                signed: false,
            }
            | RTy::Size {
                bits,
                signed: false,
            } if matches!(bits, 8 | 16 | 32 | 64) => Some(bits),
            _ => None,
        }
    }

    fn cell_key(&self, p: &c::Place) -> Option<(LocalId, Bound)> {
        let c::Place::Elem { p, index, .. } = p else {
            return None;
        };
        let (a, Ty::Array { elem, .. }) = self.slot(p)? else {
            return None;
        };
        if !matches!(
            **elem,
            Ty::Int {
                signed: false,
                width: 8 | 16 | 32 | 64,
                ..
            }
        ) {
            return None;
        }
        Some((a, self.unsigned(index)?))
    }
    // Decisions are consumed immediately. Keep all calls with observable
    // effects and all preceding evaluations. Never drop projected operands.
    pub(super) fn plan_assign(&mut self, p: &c::Place, r: &c::RVal) -> Option<Stmt> {
        let result = self.replacement(p, r)?;
        let (id, _) = self.slot(p)?;
        Some(Stmt::Assign(Place::local(id), Value::Use(result)))
    }

    fn replacement(&mut self, p: &c::Place, r: &c::RVal) -> Option<Operand> {
        let level = self.planning();
        if level == Planning::Reference {
            return None;
        }
        let Some((d, _)) = self.slot(p) else {
            self.path = Path::default();
            if level == Planning::Full
                && let c::RVal::Use { o } = r
                && let c::Operand::Copy { .. } = o
                && let Some((a, i)) = self.cell_key(p)
                && let Some(Local(v)) = self.unsigned(o)
            {
                self.path.cell = Some((a, i, v));
            }
            return None;
        };
        if self
            .orders
            .sig?
            .params
            .iter()
            .any(|(n, _)| *n == self.locals[d.0].name)
        {
            self.path.entry_snapshot = false;
        }
        self.path.kill(d);
        let previous = self.path.cell.take();
        match r {
            c::RVal::Use { o } => {
                if let Some(Local(src)) = self.unsigned(o) {
                    self.path.copy(src, d);
                }
                if level == Planning::Full
                    && let c::Operand::Copy { p } = o
                    && let Some((a, i)) = self.cell_key(p)
                    && i != Local(d)
                {
                    self.path.cell = Some((a, i, d));
                    if let Some((root, index, v)) = previous
                        && root == a
                        && index == i
                    {
                        return Some(Operand::Read(Place::local(v)));
                    }
                }
            }
            c::RVal::Replace { p: cell, o } => {
                // A replace actually stores the new element and returns the old
                // one. Preserve it even if only the new element is read later.
                self.path = Path::default();
                if level == Planning::Full
                    && let c::Operand::Copy { .. } = o
                    && let Some((a, i)) = self.cell_key(cell)
                    && let Some(Local(v)) = self.unsigned(o)
                    && v != d
                    && i != Local(d)
                {
                    self.path.cell = Some((a, i, v));
                }
            }
            c::RVal::Call {
                f:
                    c::Target {
                        callee: Callee::Fn { g },
                        ..
                    },
                args,
                ..
            } => {
                let Some(sig) = self.read_sig(g) else {
                    self.path = Path::default();
                    return None;
                };
                let Some(intrinsic) = sig.intrinsic else {
                    self.path = Path::default();
                    if level >= Planning::Semantic
                        && let Some(limit) = postcondition::result_limit(self.cx.st, sig)
                    {
                        self.path
                            .add(Order(Local(d), true, Literal(limit.get().into())));
                    }
                    return None;
                };
                if matches!(intrinsic, Intrinsic::Mem { .. }) {
                    self.path = Path::default();
                    return None;
                }
                // Orders compare mathematical unsigned values. A widening
                // cast preserves them even when Core calls it wrapping.
                // Narrowing needs an exact conversion or an existing bound.
                if let Intrinsic::Convert { mode } = intrinsic {
                    if level == Planning::Full
                        && !self.path.facts.is_empty()
                        && mode != OpMode::Overflowing
                        && let [CArg::Val { o }] = args.as_slice()
                        && let Some(Local(src)) = self.unsigned(o)
                        && let (Some(from), Some(to)) =
                            (self.unsigned_width(src), self.unsigned_width(d))
                        && (from <= to
                            || mode == OpMode::Proved
                            || decide(&self.path.facts, Op::Lt, Local(src), Literal(1u64 << to))
                                == Some(true))
                    {
                        self.path.copy(src, d);
                    }
                    return None;
                }
                let [CArg::Val { o: a }, CArg::Val { o: b }] = args.as_slice() else {
                    return None;
                };
                // Avoid two slot lookups for arithmetic without a rule.
                match intrinsic {
                    Intrinsic::Cmp { .. } => (),
                    Intrinsic::Arith {
                        op: ArithOp::Add | ArithOp::Sub,
                        mode: OpMode::Proved,
                    } if level >= Planning::Semantic => (),
                    Intrinsic::Arith {
                        op: ArithOp::Rem | ArithOp::Div | ArithOp::And | ArithOp::Shr,
                        ..
                    } if level == Planning::Full && !self.path.facts.is_empty() => (),
                    _ => return None,
                }
                let (x, y) = (self.unsigned(a)?, self.unsigned(b)?);
                let known = |op| decide(&self.path.facts, op, x, y);
                match intrinsic {
                    Intrinsic::Cmp { op } => {
                        let op = comparison(op);
                        let answer = known(op);
                        self.path.test = Some((d, answer, relation(op, x, y)));
                        return answer.map(Operand::Bool);
                    }
                    Intrinsic::Arith {
                        op: ArithOp::Sub,
                        mode: OpMode::Proved,
                    } if level >= Planning::Semantic && x != Local(d) && y != Local(d) => {
                        self.path.add(Order(y, false, x));
                        self.path.add(Order(Local(d), false, x));
                    }
                    Intrinsic::Arith {
                        op: ArithOp::Add,
                        mode: OpMode::Proved,
                    } if level >= Planning::Semantic => {
                        for input in [x, y] {
                            if input != Local(d) {
                                self.path.add(Order(input, false, Local(d)))
                            }
                        }
                    }
                    Intrinsic::Arith { op, mode }
                        if level == Planning::Full && mode != OpMode::Overflowing =>
                    {
                        // See lean/PlanningBounds.lean. Shift counts must
                        // be in range even for a wrapping shift.
                        let width = self.unsigned_width(d)?;
                        let zero = match (op, y) {
                            (ArithOp::Div | ArithOp::Rem, _)
                                if mode == OpMode::Proved && known(Op::Lt) == Some(true) =>
                            {
                                op == ArithOp::Div
                            }
                            (ArithOp::Shr, Literal(k))
                                if k < u64::from(width)
                                    && decide(&self.path.facts, Op::Lt, x, Literal(1 << k))
                                        == Some(true) =>
                            {
                                true
                            }
                            (ArithOp::And, Literal(mask))
                                if mask.wrapping_add(1).is_power_of_two()
                                    && decide(&self.path.facts, Op::Le, x, y) == Some(true) =>
                            {
                                false
                            }
                            _ => return None,
                        };
                        if zero {
                            return Some(if width == 32 {
                                Operand::U32(0)
                            } else {
                                Operand::Integer {
                                    bits: width,
                                    signed: false,
                                    value: IntegerValue::Unsigned(0),
                                }
                            });
                        }
                        if let Local(src) = x {
                            self.path.copy(src, d)
                        }
                        return match a {
                            c::Operand::Const { c } => constant(c).ok(),
                            _ => match x {
                                Local(l) => Some(Operand::Read(Place::local(l))),
                                _ => None,
                            },
                        };
                    }
                    _ => (),
                }
            }
            c::RVal::Variant { .. } | c::RVal::Repeated { .. } | c::RVal::Array { .. } => (),
            _ => self.path = Path::default(),
        }
        None
    }

    // In a place case the live arm already contains explicit payload
    // reads. A bare place needs no evaluation, and Absurd is checked
    // evidence of False at the very start of every discarded arm.
    pub(super) fn sole_arm(&self, p: &c::Place, arms: &[(String, c::Stmt)]) -> Option<usize> {
        if self.planning() < Planning::Semantic || arms.len() < 2 || self.slot(p).is_none() {
            return None;
        }
        let mut live = arms
            .iter()
            .enumerate()
            .filter(|(_, (_, b))| !matches!(b, c::Stmt::Absurd { .. }));
        let (i, _) = live.next()?;
        live.next().is_none().then_some(i)
    }

    pub(super) fn plan_case(
        &mut self,
        o: &c::Operand,
        arms: &[(String, c::CaseArm)],
        out: &mut Vec<StmtId>,
    ) -> Result<bool> {
        let level = self.planning();
        if level == Planning::Reference {
            return Ok(false);
        }
        let test = self.path.test.take();
        let (c::Operand::Copy { p } | c::Operand::Move { p }) = o else {
            self.path = Path::default();
            return Ok(false);
        };
        let Some((id, t)) = self.slot(p) else {
            self.path = Path::default();
            return Ok(false);
        };
        let boolean = *t == Ty::Bool;
        let test = test.filter(|(l, _, _)| *l == id && boolean);
        let mut live = arms
            .iter()
            .enumerate()
            .filter(|(_, (_, (_, body)))| !matches!(body, c::Stmt::Absurd { .. }));
        let only = live
            .next()
            .filter(|_| live.next().is_none() && level >= Planning::Semantic);
        let chosen = if let Some((_, Some(take), _)) = test {
            arms.iter()
                .enumerate()
                .find(|(_, a)| a.0 == if take { "true" } else { "false" })
        } else {
            only
        };
        if let Some((i, (variant, (binds, body)))) = chosen {
            let saved = self.names.clone();
            if !boolean && let Some(binds) = binds {
                // Use select_val only where the case binders and physical
                // payload fields have exactly the same positions.
                let variants = self.cx.enum_variants(t)?;
                if !variants.iter().any(|(v, fields)| {
                    v == variant
                        && fields.len() == binds.len()
                        && fields.iter().all(|t| !t.is_logical())
                }) {
                    self.path = Path::default();
                    return Ok(false);
                }
                self.select_val(o, variant, binds, out)?;
            }
            let child = self.nested(i, body)?;
            self.names = saved;
            out.push(child);
            return Ok(true);
        }
        if !boolean {
            self.path = Path::default()
        } else {
            self.path.test = test
        }
        Ok(false)
    }

    pub(super) fn branch_path(&mut self, positive: bool) {
        if let Some((_, _, Some(Order(a, s, b)))) = self.path.test.take()
            && self.planning() >= Planning::Semantic
        {
            self.path.add(if positive {
                Order(a, s, b)
            } else {
                Order(b, !s, a)
            })
        }
    }
}
