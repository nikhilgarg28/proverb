//! `asm` blocks (`asm.block`). The block's registers are locals from just
//! before it: the inputs are set there, by ordinary code, and those that its
//! value reads live until the value is made.

use super::{
    Body, Closed, Dest, Frame, LogicalParams, R, SourceError, SourceMessage, Unsupported, close,
    listed_core, payload_place, unsupported,
};
use proverb_core::chapter13 as c;
use proverb_typed as t;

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
}

/// The registers that a statement of asm code writes.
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
        if let t::ExprKind::Borrow {
            mode: t::Mode::Mut,
            place,
        } = &a.kind
            && let t::ExprKind::Local(register) = place.kind
        {
            out.push(register);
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
    let mut in_memory = 0;
    for (e, a) in es.iter().zip(args) {
        let (m, p) = match a {
            c::Arg::Val {
                o: c::Operand::Const { .. },
            } => continue,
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
                "an operand in memory outside the function's frame",
            );
        }
        let p = p.clone();
        *a = c::Arg::Mem { m, p };
        in_memory += 1;
        if in_memory > 1 {
            return unsupported(
                e.borrow().node,
                "an instruction with two operands in memory",
            );
        }
    }
    Ok(())
}

impl Body<'_> {
    pub(super) fn asm(&mut self, asm: &t::Asm, dest: Dest) -> R<()> {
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
        self.level += 1;
        let level = self.level;
        let done = self.asm_body(asm, gone, dest);
        self.level -= 1;
        done?;
        // The code has no inner scopes, so what is known at its end is known
        // after it (`asm.block.facts`).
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

    /// The instructions, the end of the asm code, and its value.
    fn asm_body(&mut self, asm: &t::Asm, gone: Vec<String>, dest: Dest) -> R<()> {
        let done = self.asm_code(asm);
        self.asm_registers = None;
        self.asm_labels.clear();
        done?;
        self.end_asm(gone);
        let held = self.holds.len();
        match asm.body.tail.as_deref() {
            Some(value) => self.expr_into(value, dest)?,
            None => self.unit_into(dest),
        }
        self.released(held)
    }

    /// The statements of asm code. Its labels become points that the code
    /// before them jumps to: the code of a point ends where control goes to
    /// another.
    fn asm_code(&mut self, asm: &t::Asm) -> R<()> {
        for s in &asm.body.stmts {
            if let t::Stmt::Label(label) = s {
                let name = self.fresh(&label.name);
                self.asm_labels.push(Label {
                    source: label.name.clone(),
                    name,
                    needs: label.needs.clone(),
                    kept: vec![],
                });
            }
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
                s => self.stmt(s)?,
            }
            i += 1;
        }
        Ok(())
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
                writes(asm, self.locals, s, &mut registers);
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
            fx.seg.written.extend(path.written.iter().cloned());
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
        let mut listed = vec![];
        for register in written {
            let x = self.local(*register);
            listed.push((x.clone(), self.fresh("v")));
            self.wrote(x);
        }
        let Label { name, kept, .. } = self.asm_labels[order].clone();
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
            gone: vec![],
            listed: listed_core(listed),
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
                code: 299,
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

    /// The end of the asm code, where the registers in `gone` end too.
    fn end_asm(&mut self, gone: Vec<String>) {
        if self.ended() {
            return;
        }
        let flow = &mut self.seg.flow;
        flow.scope.retain(|x| !gone.contains(x));
        for x in &gone {
            flow.whole.remove(x);
        }
        self.push(Frame::EndAsm { gone });
    }

    /// The place of what a register holds: search proves that it is `Set`
    /// (`asm.reg.read`).
    pub(super) fn held(&mut self, e: &t::Expr, register: &t::Expr) -> R<c::Place> {
        let p = self.place(register)?;
        if !matches!(p, c::Place::Loc { .. }) {
            return unsupported(e.node, "reading a register that is not a local");
        }
        self.registers.insert(self.next_id, register.node);
        let proof = self.hole();
        let h = self.fresh("h");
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
}
