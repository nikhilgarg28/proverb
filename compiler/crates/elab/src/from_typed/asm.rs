//! `asm` blocks (`asm.block`). The block's registers are locals from just
//! before it: the inputs are set there, by ordinary code, and those that its
//! value reads live until the value is made.

use std::ops::Range;

use super::{
    Body, Closed, Dest, Frame, LogicalParams, R, SourceError, SourceMessage, Unsupported,
    addresses, bug, close, payload_place, root, unsupported,
};
use proverb_core::chapter13 as c;
use proverb_typed as t;
use std::collections::{BTreeMap, BTreeSet};

/// A label of the asm code being lowered (`asm.label`).
#[derive(Clone)]
pub(super) struct Label {
    /// Its name in the source, and in Core.
    source: String,
    name: String,
    needs: Vec<t::LoopGive>,
    /// The kept bindings that the paths to it assign: each way in passes the
    /// proof or value it has.
    kept: Vec<t::LocalId>,
    /// The variables that some way in has given no value.
    unset: BTreeSet<t::LocalId>,
}

/// The variables among `unset`, which have no value before asm code, that may
/// have none at each of its labels, by the labels' places in `stmts`. Only an
/// instruction that writes a variable whole gives it one.
fn unset_at_labels(
    asm: &t::Asm,
    locals: &[t::LocalDecl],
    unset: BTreeSet<t::LocalId>,
    never: impl Fn(&t::Jump) -> bool,
) -> BTreeMap<usize, BTreeSet<t::LocalId>> {
    let stmts = &asm.body.stmts;
    let places: BTreeMap<&str, usize> = (stmts.iter().enumerate())
        .filter_map(|(i, s)| Some((label_of(s)?.name.as_str(), i)))
        .collect();
    let mut at: BTreeMap<usize, BTreeSet<t::LocalId>> = BTreeMap::new();
    if unset.is_empty() || places.is_empty() {
        return at;
    }
    // What a label lacks only grows, until no way in adds to it.
    let mut todo = vec![(0, unset)];
    while let Some((mut i, mut unset)) = todo.pop() {
        while let Some(s) = stmts.get(i) {
            if label_of(s).is_some() {
                let known = at.get(&i);
                if known.is_some_and(|known| unset.is_subset(known)) {
                    break;
                }
                unset.extend(known.into_iter().flatten());
                at.insert(i, unset.clone());
            }
            let mut written = vec![];
            writes(asm, locals, s, &mut written);
            for x in written {
                unset.remove(&x);
            }
            if let t::Stmt::Expr(e) = s
                && let t::ExprKind::Jump(jump) = &e.kind
                && let Some(to) = places.get(jump.to.as_str())
            {
                todo.push((*to, unset.clone()));
                if never(jump) {
                    break;
                }
            }
            i += 1;
        }
    }
    at
}

/// The variable that a place is, or is a part of.
fn variable(mut place: &t::Expr) -> Option<t::LocalId> {
    loop {
        place = match &place.kind {
            t::ExprKind::Local(x) => return Some(*x),
            t::ExprKind::Field { base, .. } | t::ExprKind::Index { base, .. } => base,
            _ => return None,
        };
    }
}

/// The registers and variables that a statement of asm code writes.
fn writes(asm: &t::Asm, locals: &[t::LocalDecl], s: &t::Stmt, out: &mut Vec<t::LocalId>) {
    let (t::Stmt::Expr(e) | t::Stmt::Let { init: Some(e), .. }) = s else {
        return;
    };
    let call = match &e.kind {
        t::ExprKind::Jump(jump) => &jump.call,
        _ => e,
    };
    let t::ExprKind::Call { args, needs, .. } = &call.kind else {
        return;
    };
    for a in args {
        let a = match &a.kind {
            t::ExprKind::Memory(memory) => &memory.operand,
            _ => a,
        };
        if let t::ExprKind::Borrow {
            mode: t::Mode::Mut,
            place,
        } = &a.kind
            && let Some(x) = variable(place)
        {
            out.push(x);
        }
    }
    let registers = asm.inputs.iter().map(|(register, _)| register);
    let registers: Vec<_> = registers.chain(&asm.new).copied().collect();
    for entry in needs {
        if let t::Entry::Perm {
            ty,
            mode: t::Mode::Mut,
            ..
        } = entry
        {
            let of_ty = |r: &&t::LocalId| locals[r.0 as usize].ty == *ty;
            out.extend(registers.iter().find(of_ty));
        }
    }
}

/// The kept binding that a statement of asm code assigns.
fn assigns(s: &t::Stmt) -> Option<t::LocalId> {
    if let t::Stmt::Expr(e) = s
        && let t::ExprKind::Assign { place, .. } = &e.kind
        && let t::ExprKind::Local(h) = place.kind
    {
        return Some(h);
    }
    None
}

fn label_of(s: &t::Stmt) -> Option<&t::Label> {
    match s {
        t::Stmt::Label(label) => Some(label),
        _ => None,
    }
}

/// The labels, by their places in `stmts`, whose code the end of the code is
/// in: the last label, the one whose code its paths split in, and so on.
fn labels_to_end(stmts: &[t::Stmt]) -> Vec<usize> {
    let mut out = vec![];
    let mut code = stmts.len();
    while let Some(i) = stmts[..code].iter().rposition(|s| label_of(s).is_some()) {
        out.push(i);
        code = label_of(&stmts[i]).map_or(0, |label| label.branch as usize);
    }
    out
}

/// The register that a struct names, as Core has it.
pub(super) fn register(r: &t::Register) -> c::Register {
    c::Register {
        arch: r.arch.clone(),
        name: r.name.clone(),
        flag: r.flag,
    }
}

/// A proof that the signature of an instruction asks for: about the form of
/// its operands (`asm.operand.form.contract`), or that the CPU has a feature
/// (`asm.arch.has`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Asked {
    /// Its place among the proofs that a call passes.
    entry: usize,
    /// The last parameter whose form it speaks of, if it speaks of one.
    param: Option<usize>,
    /// It as the signature says it, without `unfold!`.
    condition: String,
}

/// What an instruction asks for, at the operand that has to meet it or else at
/// the call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AskedForm {
    pub node: t::NodeId,
    /// As the instruction's signature says it, without `unfold!`.
    pub condition: String,
    /// The operand, or `None` for a feature of the CPU.
    pub operand: Option<AskedOperand>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AskedOperand {
    /// What the operand is, in words.
    pub is: &'static str,
    /// The number the operand is, where it is a constant.
    pub constant: Option<u128>,
}

fn asked_operand(arg: Option<&c::Arg>) -> AskedOperand {
    let (is, constant) = match arg {
        Some(c::Arg::Val {
            o: c::Operand::Const { c },
        }) => ("a constant", c.bits()),
        Some(c::Arg::Mem { .. } | c::Arg::MemAt { .. }) => ("in memory", None),
        _ => ("a register", None),
    };
    AskedOperand { is, constant }
}

/// The proofs that the signature of `f` asks for about the form of operands
/// and the features of the CPU.
pub(super) fn asked(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<Asked> {
    if f.attrs.instruction.is_none() {
        return vec![];
    }
    let proof = |ty: t::TyId| match &d.tys[ty.0 as usize] {
        t::Ty::Proof(p) => Some(&d.terms[p.0 as usize]),
        _ => None,
    };
    let (proofs, params): (Vec<_>, Vec<_>) =
        (f.params.iter()).partition(|p| t::is_evidence(&d.tys, p.ty));
    let tys = (proofs.iter().map(|p| p.ty)).chain(f.needs.iter().map(|q| q.ty));
    let mut out = vec![];
    for (entry, ty) in tys.filter(|ty| t::is_evidence(&d.tys, *ty)).enumerate() {
        let mut last = None;
        let Some(p) = proof(ty) else { continue };
        let Some(condition) = said(d, f, p, &mut last) else {
            continue;
        };
        let param = last.and_then(|x| params.iter().position(|p| p.local == x));
        if param.is_some() || feature(d, p) {
            out.push(Asked {
                entry,
                param,
                condition,
            });
        }
    }
    out
}

/// Whether `e` says that the CPU has a feature (`asm.arch.has`).
fn feature(d: &t::TypedDecl, e: &t::Expr) -> bool {
    let t::ExprKind::PropApp { prop, .. } = &e.kind else {
        return false;
    };
    let path = d.path_of(*prop);
    path.starts_with("foundation::arch::") && path.ends_with("::Has")
}

/// The condition `e` in words of the source, where it is a call about forms
/// or features, or several of them with `&&` or `||`. `last` is the last
/// parameter whose form it names.
fn said(
    d: &t::TypedDecl,
    f: &t::FnDecl,
    e: &t::Expr,
    last: &mut Option<t::LocalId>,
) -> Option<String> {
    match &e.kind {
        t::ExprKind::Unfold { call } => said(d, f, call, last),
        t::ExprKind::Call { callee, args, .. } => {
            let name = d.path_of(callee.item).rsplit("::").next()?;
            let args = args.iter().map(|a| said(d, f, a, last));
            let args = args.collect::<Option<Vec<_>>>()?;
            Some(format!("{name}({})", args.join(", ")))
        }
        t::ExprKind::LogicOp { op, args } => {
            let op = match op {
                t::LogicOp::And => " && ",
                t::LogicOp::Or => " || ",
                _ => return None,
            };
            let args = args.iter().map(|a| said(d, f, a, last));
            Some(args.collect::<Option<Vec<_>>>()?.join(op))
        }
        t::ExprKind::Form(x) => {
            let t::ExprKind::Local(x) = x.kind else {
                return None;
            };
            *last = Some(x);
            Some(format!("operand!({})", f.locals[x.0 as usize].name))
        }
        t::ExprKind::Lit(t::Lit::Int(n)) => Some(n.clone()),
        t::ExprKind::PropApp { prop, args, .. } => {
            let args: Option<Vec<_>> = args.iter().map(|a| said(d, f, a, last)).collect();
            let path = d.path_of(*prop);
            let name = path.rsplit("::").next().unwrap_or(path);
            Some(format!("{name}({})", args?.join(", ")))
        }
        t::ExprKind::Variant { variant, fields } if fields.is_empty() => Some(variant.clone()),
        _ => None,
    }
}

/// The variant of a register that holds something (`asm.reg`).
const SET: &str = "Set";

/// The operands of an instruction: registers of its block, what they hold,
/// constants, and any other place in memory (`asm.operand`). It reads its
/// inputs before it writes, so one may be in a register that it changes
/// (`asm.operand.order`).
pub(super) fn operands<E: std::borrow::Borrow<t::Expr>>(
    registers: &[String],
    es: &[E],
    args: &mut [c::Arg],
) -> R<()> {
    for (e, a) in es.iter().zip(args) {
        let (m, p) = match a {
            c::Arg::Val {
                o: c::Operand::Const { .. },
            }
            | c::Arg::Part { .. }
            | c::Arg::Addr { .. }
            | c::Arg::MemAt { .. } => continue,
            c::Arg::Mut { p } => (c::Mode::Mut, p),
            c::Arg::Shr { p } => (c::Mode::Shr, p),
            c::Arg::Val {
                o: c::Operand::Copy { p },
            } => (c::Mode::Val, p),
            _ => return unsupported(e.borrow().node, "an operand of this form"),
        };
        if p.register_root().is_some_and(|x| registers.contains(x)) {
            continue;
        }
        if p.frame_root().is_none() {
            return unsupported(
                e.borrow().node,
                "an operand in memory that is behind a borrow, or at an index that is not a number",
            );
        }
        let p = p.clone();
        *a = c::Arg::Mem { m, p };
    }
    Ok(())
}

impl Body<'_> {
    /// An asm block for its value, which goes to `dest`.
    pub(super) fn asm(&mut self, asm: &t::Asm, dest: Dest) -> R<()> {
        // what the function's value needs stays known (see `block_into`)
        let result = matches!(&dest, Dest::Place(c::Place::Loc { x }, _)
            if self.result_temp.as_ref() == Some(x));
        self.asm_with(asm, result, |this, tail| {
            match tail {
                Some(value) => this.expr_into(value, dest)?,
                None => this.unit_into(dest),
            }
            Ok(())
        })
    }

    /// An asm block whose value `finish` takes, at the end of its code.
    pub(super) fn asm_with(
        &mut self,
        asm: &t::Asm,
        result: bool,
        finish: impl FnOnce(&mut Self, Option<&t::Expr>) -> R<()>,
    ) -> R<()> {
        let depth = self.seg.flow.scope.len();
        let mut inputs = vec![];
        for (register, set) in &asm.inputs {
            let x = self.declare_register(set.node, *register)?;
            let place = c::Place::Loc { x: x.clone() };
            self.expr_into(set, Dest::Place(place, set.node))?;
            if self.ended() {
                return Ok(());
            }
            inputs.push(x);
        }
        let mut new = vec![];
        for register in &asm.new {
            new.push(self.declare_register(asm.body.node, *register)?);
        }
        let kept: Vec<String> = asm.kept.iter().map(|r| self.local(*r)).collect();
        let gone: Vec<String> = (inputs.iter().chain(&new))
            .filter(|x| !kept.contains(x))
            .cloned()
            .collect();
        // each holds something, if nothing that is known (`asm.reg`)
        self.seg.flow.whole.extend(new.iter().cloned());
        self.asm_registers = Some(inputs.iter().chain(&new).cloned().collect());
        self.push(Frame::Asm {
            arch: asm.arch.clone(),
            inputs,
            new,
        });
        let facts = self.scoped_facts.len();
        let first = self.seg.frames.len();
        self.level += 1;
        let level = self.level;
        let mut code = (facts, first);
        let done = self.asm_code(asm);
        self.asm_registers = None;
        self.asm_labels.clear();
        let done = done.and_then(|()| {
            self.end_asm(gone);
            code = (self.scoped_facts.len(), self.seg.frames.len());
            let held = self.holds.len();
            finish(self, asm.body.tail.as_deref())?;
            self.released(held)
        });
        self.level -= 1;
        let mut changed = std::mem::take(&mut self.asm_changed);
        done?;
        let own = self.seg.flow.scope.get(depth..).unwrap_or_default();
        changed.retain(|x| !own.contains(x));
        if !result && !self.ended() {
            self.end_changed(facts..code.0, first..code.1, &changed);
        }
        // The code has no inner scopes, so what is known at its end is known
        // after it, and what its value says is known where that goes.
        for (_, known) in &mut self.scoped_facts[facts..] {
            *known = self.level;
        }
        self.leave_scope(level)?;
        self.alias_holds.retain(|(l, _)| *l < level);
        if !self.ended() {
            self.end_to(depth)?;
        }
        Ok(())
    }

    /// End those of a block's `facts`, bound by its `frames`, that name a
    /// variable among `changed`, which the block changed (`asm.block.facts`).
    fn end_changed(&mut self, facts: Range<usize>, frames: Range<usize>, changed: &[String]) {
        if changed.is_empty() {
            return;
        }
        let names = |x: Option<&str>| x.is_some_and(|x| changed.iter().any(|y| y == x));
        let mut ended: Vec<String> = vec![];
        for (_, f) in &self.seg.frames[frames] {
            match f {
                Frame::Assign {
                    r: c::RVal::Call { args, binds, .. },
                    ..
                }
                | Frame::Branch {
                    r: c::RVal::Call { args, binds, .. },
                    ..
                } if args
                    .iter()
                    .any(|a| matches!(a, c::Arg::Mem { p, .. } | c::Arg::MemAt { p, .. } if names(super::root(p)))) =>
                {
                    ended.extend(binds.iter().cloned());
                }
                Frame::LetE {
                    x,
                    ty: c::LogicalTy::Ty { r#type },
                    ..
                } if (r#type.holes(self.st).iter()).any(|(_, now)| names(now.as_deref())) => {
                    ended.push(x.clone());
                }
                _ => {}
            }
        }
        let known: Vec<_> = self.scoped_facts.drain(facts.clone()).collect();
        let (gone, kept): (Vec<_>, Vec<_>) =
            known.into_iter().partition(|(x, _)| ended.contains(x));
        self.scoped_facts.splice(facts.start..facts.start, kept);
        for (x, _) in gone {
            self.end_fact(&x);
        }
    }

    /// The statements of asm code. Its labels become points that the code
    /// before them jumps to: the code of a point ends where control goes to
    /// another.
    fn asm_code(&mut self, asm: &t::Asm) -> R<()> {
        // Stack data is the block's from its start, so that it is there on
        // every way into a label. It holds nothing until it is written.
        for s in &asm.body.stmts {
            if self.is_stack_data(s) {
                self.stmt(s)?;
            }
        }
        for s in &asm.body.stmts {
            if let t::Stmt::Label(label) = s {
                let name = self.fresh(&label.name);
                self.asm_labels.push(Label {
                    source: label.name.clone(),
                    name,
                    needs: label.needs.clone(),
                    kept: vec![],
                    unset: BTreeSet::new(),
                });
            }
        }
        let mut written = vec![];
        for s in &asm.body.stmts {
            writes(asm, &self.locals, s, &mut written);
        }
        let unset = written.into_iter();
        let unset = unset.filter(|x| !self.seg.flow.whole.contains(&self.local(*x)));
        let unset = unset_at_labels(asm, &self.locals, unset.collect(), |jump| {
            self.tys.d.ty(jump.call.ty) == &t::Ty::Never
        });
        for (label, unset) in self.asm_labels.iter_mut().zip(unset.into_values()) {
            label.unset = unset;
        }
        let to_end = labels_to_end(&asm.body.stmts);
        self.asm_from(asm, 0, true, &to_end)
    }

    /// The code from statement `i` until control goes to a label or ends.
    /// `opens`: the labels whose paths split at `i` are still to be opened.
    fn asm_from(&mut self, asm: &t::Asm, mut i: usize, mut opens: bool, to_end: &[usize]) -> R<()> {
        let stmts = &asm.body.stmts;
        while !self.ended() {
            if opens && let Some(label) = self.open_labels(asm, i, to_end)? {
                i = label + 1;
                continue;
            }
            opens = true;
            let Some(s) = stmts.get(i) else { break };
            match s {
                t::Stmt::Label(label) => {
                    self.at = label.node;
                    self.arrive(&label.name, &[])?;
                }
                t::Stmt::Expr(e) | t::Stmt::Let { init: Some(e), .. }
                    if let t::ExprKind::Jump(jump) = &e.kind =>
                {
                    self.asm_jump(jump)?;
                }
                s if self.is_stack_data(s) => {}
                s => self.stmt(s)?,
            }
            i += 1;
        }
        Ok(())
    }

    /// `let mut s: T;` (`asm.stack`).
    fn is_stack_data(&self, s: &t::Stmt) -> bool {
        matches!(s, t::Stmt::Let { pat, init: None, .. }
            if !matches!(self.tys.d.ty(pat.ty), t::Ty::Proof(_)))
    }

    /// Open the labels whose paths split before statement `at`
    /// (`asm.label.facts`). Where the end of the code is after one of them,
    /// what follows is its code: gives that label.
    fn open_labels(&mut self, asm: &t::Asm, at: usize, to_end: &[usize]) -> R<Option<usize>> {
        let stmts = &asm.body.stmts;
        // each with its place among all the labels
        let labels = stmts.iter().enumerate();
        let labels = labels.filter_map(|(i, s)| Some((i, label_of(s)?)));
        let here: Vec<(usize, usize, &t::Label)> = labels
            .enumerate()
            .filter(|(_, (_, label))| label.branch as usize == at)
            .map(|(order, (i, label))| (order, i, label))
            .collect();
        if here.is_empty() {
            return Ok(None);
        }
        let mut written = vec![];
        for (order, _, label) in &here {
            let mut registers = vec![];
            let mut kept = vec![];
            for i in &label.paths {
                let s = &stmts[*i as usize];
                writes(asm, &self.locals, s, &mut registers);
                kept.extend(assigns(s).filter(|h| self.kept.contains_key(h)));
            }
            registers.sort_unstable();
            registers.dedup();
            // a proof's template reads only what is declared before it
            kept.sort_unstable();
            kept.dedup();
            self.asm_labels[*order].kept = kept;
            written.push(registers);
        }
        let goes_on = here.iter().map(|(_, i, _)| *i).find(|i| to_end.contains(i));
        let node = self.at;
        let flow = self.seg.flow.clone();
        let closed = |fx: &mut Self, code: &mut dyn FnMut(&mut Self) -> R<()>| -> R<Closed> {
            let ((), path) = fx.on_path(flow.clone(), |fx| code(fx))?;
            fx.seg.flow.written.extend(&path.flow.written);
            fx.at = node;
            let tail = path.tail.expect("control goes to a label or ends");
            Ok(close(path.frames, tail))
        };
        let rest = match goes_on {
            Some(_) => Some(closed(self, &mut |fx| fx.asm_from(asm, at, false, to_end))?),
            None => None,
        };
        let mut points = vec![];
        let mut open = None;
        for ((order, i, label), written) in here.iter().zip(&written) {
            if goes_on == Some(*i) {
                // in this path, after the others are built
                open = Some((points.len(), *order, *label, written));
                continue;
            }
            let mut head = None;
            let body = closed(self, &mut |fx| {
                let (point, proved) = fx.enter_label(*order, label, written)?;
                head = Some(point);
                fx.after_kept(proved)?;
                fx.asm_from(asm, i + 1, true, to_end)
            })?;
            points.push((head.expect("the label was entered"), Some(body)));
        }
        let mut proved = vec![];
        if let Some((place, order, label, written)) = open {
            let (head, kept) = self.enter_label(order, label, written)?;
            points.insert(place, (head, None));
            proved = kept;
        }
        self.push(Frame::Labels { points, rest });
        self.after_kept(proved)?;
        Ok(goes_on)
    }

    /// What is known after a label: its registers that a path to it writes
    /// hold new values, and its parameters are the proofs that every way in
    /// passes. Gives the kept bindings among those, with what each proves.
    fn enter_label(
        &mut self,
        order: usize,
        label: &t::Label,
        written: &[t::LocalId],
    ) -> R<(c::LabelHead, Vec<(t::LocalId, c::TmTree)>)> {
        self.at = label.node;
        let Label {
            name, kept, unset, ..
        } = self.asm_labels[order].clone();
        let mut listed = vec![];
        let mut gone = vec![];
        for x in written {
            let whole = !unset.contains(x);
            let x = self.local(*x);
            if whole {
                listed.push((x.clone(), self.fresh("v")));
                self.seg.flow.whole.insert(x.clone());
            } else {
                gone.push(x.clone());
                self.seg.flow.whole.remove(&x);
            }
            self.wrote(&c::Place::Loc { x });
        }
        let (values, proofs): (Vec<_>, Vec<_>) =
            kept.into_iter().partition(|h| self.holds_value(*h));
        let mut params: LogicalParams = vec![];
        for h in values {
            params.extend(self.kept_param(h, None)?.0);
        }
        for need in &label.needs {
            let prop = self.label_entry(need)?;
            let x = match need.local {
                Some(h) => {
                    if !self.contract.contains(&h) {
                        self.contract.push(h);
                    }
                    self.local(h)
                }
                None => self.fresh("e"),
            };
            for (x, prop) in prop.entry(&x) {
                let r#type = self.id(prop);
                params.push((x, c::LogicalTy::Ty { r#type }));
            }
        }
        let mut proved = vec![];
        for h in proofs {
            let (own, prop) = self.kept_param(h, None)?;
            params.extend(own);
            self.seg.flow.dirty.remove(&h);
            proved.extend(prop.map(|prop| (h, prop)));
        }
        let head = c::LabelHead {
            name,
            order: order + 1,
            gone,
            listed: listed.into_iter().map(c::Listed::from).collect(),
            params,
        };
        Ok((head, proved))
    }

    /// What an entry of a label proves, at the values the places have here.
    fn label_entry(&mut self, need: &t::LoopGive) -> R<super::Read> {
        let t::Ty::Proof(prop) = *self.tys.d.ty(need.ty) else {
            return unsupported(
                self.at,
                "a label that asks for something other than a proof",
            );
        };
        self.read(|tys, s| tys.term(tys.d.term(prop), s))
    }

    /// Go to a label from here, with the proofs it asks for.
    fn arrive(&mut self, to: &str, entries: &[t::Entry]) -> R<()> {
        let Some(label) = self.asm_labels.iter().find(|l| l.source == to).cloned() else {
            return unsupported(self.at, "a jump out of its block");
        };
        let (values, proofs): (Vec<_>, Vec<_>) =
            label.kept.iter().partition(|h| self.holds_value(**h));
        let mut args = vec![];
        for h in values {
            args.extend(self.kept_proof(h, None, None)?);
        }
        // a later entry may speak of an earlier one, by its name
        let mut names = vec![];
        for (k, need) in label.needs.iter().enumerate() {
            let prop = self.label_entry(need)?;
            for x in prop.needs() {
                let t = self.id(&c::TmTree::Var { x });
                args.push(c::LArg::Term { t });
            }
            let (prop, _) = self.settle(prop);
            let proof = match entries.get(k) {
                Some(t::Entry::Given(p)) => self.logic_term(p)?,
                _ => {
                    let id = self.next_id;
                    self.next_id += 1;
                    c::TmTree::Hole { id }
                }
            };
            let x = self.fresh("q");
            self.let_fact(x.clone(), &prop, &proof);
            if let Some(h) = need.local {
                let name = std::mem::replace(&mut self.names[h.0 as usize], x.clone());
                names.push((h, name));
            }
            let t = self.id(&c::TmTree::Var { x });
            args.push(c::LArg::Term { t });
        }
        for (h, name) in names {
            self.names[h.0 as usize] = name;
        }
        for h in proofs {
            let dirty = self.seg.flow.dirty.get(&h).cloned().unwrap_or_default();
            if let Some(source) = self.stale_reads(h, &dirty)?.pop_first() {
                return Err(self.stale_at_label(h, &source, to));
            }
            args.extend(self.kept_proof(h, None, None)?);
        }
        self.end_with(
            c::Stmt::Jump {
                j: label.name,
                args,
            },
            vec![],
        );
        Ok(())
    }

    /// A way into a label leaves `h` a proof about an earlier value.
    fn stale_at_label(&self, h: t::LocalId, source: &super::Source, to: &str) -> Unsupported {
        let shown = |x: &str| {
            let at = self.names.iter().position(|name| name == x);
            at.map_or("something", |i| self.locals[i].name.as_str())
                .to_owned()
        };
        let read = match source {
            super::Source::Place(x) => shown(x),
            super::Source::Value(v) => self.locals[v.0 as usize].name.clone(),
        };
        let h = &self.locals[h.0 as usize].name;
        Unsupported {
            node: self.at,
            construct: "a proof about an earlier value at a jump".into(),
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: proverb_types::codes::ASM_CODE.0,
                message: SourceMessage::Text(
                    format!("`{h}` is a proof about what `{read}` held before: assign it again before this jump").into(),
                ),
                help: format!(
                    "The code after `{to}` takes `{h}` as a proof about what `{read}` holds there."
                ),
            }),
            internal: false,
            file: None,
        }
    }

    /// A jump (`asm.jump`): the way into the label knows that it jumped, and
    /// the next statement that it did not.
    fn asm_jump(&mut self, jump: &t::Jump) -> R<()> {
        self.at = jump.call.node;
        let r = self.rval(&jump.call)?;
        let ((), way) = self.on_path(self.seg.flow.clone(), |fx| {
            fx.arrive(&jump.to, &jump.entries)
        })?;
        let (taken, origins) = close(way.frames, way.tail.expect("it goes to the label"));
        self.at = jump.call.node;
        if self.tys.d.ty(jump.call.ty) == &t::Ty::Never {
            let taken = Box::new(taken);
            self.end_with(c::Stmt::Goto { r, taken }, vec![origins]);
            return Ok(());
        }
        let h = self.fresh("h");
        self.push(Frame::Branch {
            r,
            h,
            taken: (taken, origins),
        });
        Ok(())
    }

    /// Declare the local of a register, which holds nothing yet.
    fn declare_register(&mut self, node: t::NodeId, register: t::LocalId) -> R<String> {
        let ty = self.body_ty(node, self.f_local_ty(register))?;
        let x = self.local(register);
        self.declare(x.clone(), ty);
        Ok(x)
    }

    /// The end of the asm code, where the registers in `gone` lose what they
    /// hold. Their locals end with the scope of the block.
    fn end_asm(&mut self, gone: Vec<String>) {
        if self.ended() {
            return;
        }
        for x in &gone {
            self.seg.flow.whole.remove(x);
        }
        self.push(Frame::EndAsm { gone });
    }

    /// The place of what a register holds: search proves that it is `Set`
    /// (`asm.reg.read`).
    pub(super) fn held(&mut self, e: &t::Expr, register: &t::Expr) -> R<c::Place> {
        let p = self.place(register)?;
        let c::Place::Loc { x } = &p else {
            return unsupported(e.node, "reading a register that is not a local");
        };
        self.registers.insert(self.next_id, register.node);
        let proof = self.hole();
        let h = self.fresh("h");
        self.read_registers.insert(x.clone(), format!("{h}.0"));
        let at = std::mem::replace(&mut self.at, e.node);
        self.push(Frame::Select {
            p: p.clone(),
            v: SET.to_owned(),
            proof,
            h,
        });
        self.at = at;
        Ok(payload_place(&p, SET, 0))
    }

    /// Name the pointer of the place `p` (`core.place.ptr`). What is known
    /// of its address is known from here on.
    pub(super) fn pointer(&mut self, node: t::NodeId, p: c::Place) -> String {
        let named = addresses::name(&p);
        let q = named.unwrap_or_else(|| self.fresh("ptr"));
        self.name_pointer(node, q.clone(), p);
        q
    }

    /// `x.ptr()` stands in the logical code of the next statement as `q`.
    pub(super) fn point(&mut self, q: String, place: &t::Expr) -> R<()> {
        if !self.seg.pointers.contains(&q) {
            let p = self.place(place)?;
            self.name_pointer(place.node, q, p);
        }
        Ok(())
    }

    /// Name the pointer of `p` as `q`, unless that is its name already.
    fn name_pointer(&mut self, node: t::NodeId, q: String, p: c::Place) {
        if !self.seg.pointers.insert(q.clone()) {
            return;
        }
        // The signature gives the pointer alone. What is known of its address
        // comes with a second name for it.
        let q = match self.given_pointers.contains(&q) {
            true => self.fresh("ptr"),
            false => q,
        };
        let h = self.fresh(addresses::ADDRESS);
        let at = std::mem::replace(&mut self.at, node);
        self.push(Frame::Address { q, h, p });
        self.at = at;
    }

    /// The pointers that the signature of the function at `path` names, of
    /// the places that a call of it lends (`core.place.ptr.param`).
    pub(super) fn call_pointers(
        &mut self,
        node: t::NodeId,
        path: &str,
        args: &[c::Arg],
    ) -> R<Vec<c::LArg>> {
        let mut largs = vec![];
        for (i, way) in self.tys.gives_count(path).pointers {
            let Some(c::Arg::Shr { p } | c::Arg::Mut { p }) = args.get(i) else {
                return unsupported(node, "the address of several places lent as one tuple");
            };
            let part = way
                .into_iter()
                .fold(p.clone(), |p, f| c::Place::Field { p: Box::new(p), f });
            let q = self.pointer(node, part);
            largs.push(c::LArg::Term {
                t: self.id(&c::TmTree::Var { x: q }),
            });
        }
        Ok(largs)
    }

    /// The forms that the signature of the instruction at `path` names, of
    /// what a call of it passes (`core.asm.form`).
    pub(super) fn call_forms(
        &mut self,
        node: t::NodeId,
        path: &str,
        args: &[c::Arg],
    ) -> R<Vec<c::Tm>> {
        let mut forms = vec![];
        for (i, operand) in self.tys.gives_count(path).forms {
            let Some(arg) = args.get(i) else {
                return bug(node, "nothing is passed for an operand");
            };
            let (form, number) = self.form_of(node, arg)?;
            let form = c::tree::c(&format!("{operand}.{form}"), &[]);
            forms.push(self.id(&c::tree::app(form, number)));
        }
        Ok(forms)
    }

    /// Note, for the errors, which of the proofs `largs` that a call of the
    /// instruction at `path` leaves to search ask for the form of an operand.
    /// `nodes` are where the arguments are written.
    pub(super) fn ask_forms(
        &mut self,
        call: t::NodeId,
        path: &str,
        largs: &[c::LArg],
        args: &[c::Arg],
        nodes: &[t::NodeId],
    ) {
        for asked in self.tys.gives_count(path).asked {
            let Some(c::LArg::Term { t }) = largs.get(asked.entry) else {
                continue;
            };
            let Some(id) = c::terms::hole(self.st, *t) else {
                continue;
            };
            let (node, operand) = match asked.param {
                Some(param) => {
                    let Some(&node) = nodes.get(param) else {
                        continue;
                    };
                    (node, Some(asked_operand(args.get(param))))
                }
                None => (call, None),
            };
            let form = AskedForm {
                node,
                condition: asked.condition,
                operand,
            };
            self.asked_forms.insert(id, form);
        }
    }

    /// The constructor of `Operand` that the form of `arg` is, and its number.
    fn form_of(&mut self, node: t::NodeId, arg: &c::Arg) -> R<(&'static str, c::TmTree)> {
        let nat = c::tree::nat;
        match arg {
            c::Arg::Mut { p }
            | c::Arg::Part { p, .. }
            | c::Arg::Val {
                o: c::Operand::Copy { p },
            } => {
                let held = p.register_root().and_then(|x| self.owned.get(x));
                let named = match held {
                    Some(c::Ty::Named { args, .. }) => args.first(),
                    _ => None,
                };
                let number = match named {
                    Some(c::Ty::Named { name, .. }) => {
                        self.tys.env.registers.get(name.as_str()).copied()
                    }
                    _ => None,
                };
                match number {
                    Some(n) => Ok(("Register", nat(n.into()))),
                    None => unsupported(node, "the form of an operand that is no such register"),
                }
            }
            c::Arg::Mem { p, .. } => {
                // the pointer of the whole first, so that the alignment of the
                // whole and the distance of two parts are known of a part
                if let Some(x) = root(p) {
                    let whole = c::Place::Loc { x: x.to_owned() };
                    self.pointer(node, whole);
                }
                let q = self.pointer(node, p.clone());
                Ok(("Memory", addresses::address_number(&q)))
            }
            c::Arg::MemAt { at, .. } => {
                let held = |o: &c::Operand| {
                    let c::Operand::Copy { p } = o else {
                        return bug(node, "an address of what is no register");
                    };
                    match root(p).and_then(|x| self.read_registers.get(x)) {
                        Some(y) => {
                            let y = c::TmTree::Var { x: y.clone() };
                            Ok(c::tree::int_model_of(64, false, y))
                        }
                        None => bug(node, "an address of what no register holds"),
                    }
                };
                let mut sum = held(&at.sum.base)?;
                if let Some((r, scale)) = &at.sum.index {
                    let part = c::tree::nat_op("Nat.mul", held(r)?, nat((*scale).into()));
                    sum = c::tree::nat_op("Nat.add", sum, part);
                }
                if at.sum.disp != 0 {
                    let disp = nat((at.sum.disp as u64).into());
                    sum = c::tree::nat_op("Nat.add", sum, disp);
                }
                Ok(("Memory", c::tree::nat_op("Nat.mod", sum, nat(1 << 64))))
            }
            c::Arg::Val {
                o: c::Operand::Const { c },
            } if let Some(n) = c.bits() => Ok(("Constant", nat(n))),
            _ => unsupported(node, "the form of this operand"),
        }
    }

    /// The place of the value `e`, a pointer.
    pub(super) fn pointer_value(&mut self, e: &t::Expr) -> R<c::Place> {
        if let c::Operand::Copy { p } | c::Operand::Move { p } = self.operand(e)? {
            return Ok(p);
        }
        unsupported(e.node, "a pointer that is no place")
    }

    /// `r.ptr(q)` (`core.rval.ptr`): search proves that the register holds
    /// `q.addr()`.
    pub(super) fn pointer_at(
        &mut self,
        e: &t::Expr,
        register: &t::Expr,
        pointer: &t::Expr,
    ) -> R<c::RVal> {
        let ty = self.body_ty(e.node, e.ty)?;
        let p = self.place(register)?;
        let q = self.logic_id(pointer)?;
        self.pointer_proofs
            .insert(self.next_id, (register.node, pointer.node));
        let h = self.hole();
        Ok(c::RVal::Ptr { ty, p, q, h })
    }

    /// `b + r * k + n`, of what registers hold.
    pub(super) fn address_sum(&mut self, address: &t::Address) -> R<c::AddrSum> {
        Ok(c::AddrSum {
            base: self.operand(&address.base)?,
            index: match &address.index {
                Some((register, scale)) => Some((self.operand(register)?, *scale)),
                None => None,
            },
            disp: address.offset,
        })
    }

    /// The lowest bits of a register as the input `e` (`core.asm.part`):
    /// where the whole number has to fit, search proves that it does.
    pub(super) fn register_part(
        &mut self,
        e: &t::Expr,
        register: &t::Expr,
        fits: bool,
    ) -> R<c::Arg> {
        let ty = self.body_ty(e.node, e.ty)?;
        let c::Ty::Int { width, .. } = ty else {
            return unsupported(e.node, "a part of a register that is no integer");
        };
        let p = self.place(register)?;
        let proof = if fits {
            self.parts.insert(self.next_id, (e.node, width));
            Some(self.hole())
        } else {
            None
        };
        Ok(c::Arg::Part { ty, p, proof })
    }

    /// The operand `a.mem(&p)` (`core.asm.mem.at`): search proves that `a`
    /// is the address of `p`.
    pub(super) fn memory_at(&mut self, node: t::NodeId, memory: &t::Memory) -> R<c::Arg> {
        let sum = self.address_sum(&memory.address)?;
        let (m, place) = match &memory.operand.kind {
            t::ExprKind::Use { place, .. } => (c::Mode::Val, place),
            t::ExprKind::Borrow { mode, place } => match mode {
                t::Mode::Shr => (c::Mode::Shr, place),
                t::Mode::Mut => (c::Mode::Mut, place),
                t::Mode::Val => return unsupported(node, "a borrow by value"),
            },
            _ => return unsupported(node, "a memory operand that lends no place"),
        };
        // Its indices are terms, so to read the place twice runs nothing
        // twice. The bounds are proved at each use.
        let named = self.place(place)?;
        self.pointer(node, named);
        let p = self.place(place)?;
        if m == c::Mode::Mut
            && let Some(x) = root(&p)
        {
            let x = x.to_string();
            self.wrote(&c::Place::Loc { x });
        }
        self.addresses.insert(self.next_id, memory.operand.node);
        let proof = self.hole();
        Ok(c::Arg::MemAt {
            m,
            p,
            at: c::MemAddr { sum, proof },
        })
    }
}
