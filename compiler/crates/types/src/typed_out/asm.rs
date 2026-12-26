//! `asm` blocks (RFC 0121) in the typed tree. A register is a local of the
//! block, and an operand or a value that reads one reads what it holds.

use super::{Emit, R, Unsupported, unsupported};
use crate::asm_flow::{Flow, Step};
use crate::check::asm::register_variant;
use crate::check::asm_jump::{label_needs, label_parameter};
use crate::check::asm_memory::{Operand, method};
use crate::check::asm_names::named_place;
use crate::check::{exprs, first_expr};
use crate::items::last_segment;
use crate::items::{FnSig, Sigs};
use crate::ty::{IntTy, Kind, Std, Ty};
use proverb_resolve::{Def, FileId, ItemId, LocalKind, Resolved};
use proverb_syntax::{Kind as K, Node};
use proverb_typed as t;

/// The variant of a register that holds something.
const SET: &str = "Set";

/// The architecture a file of `foundation::arch::<arch>` declares things of,
/// and whether the file is of its module `names`.
fn arch_of(resolved: &Resolved, file: FileId) -> Option<(&str, bool)> {
    let world = &resolved.world;
    let module = world.file(file).module;
    if !world.in_arch(module) {
        return None;
    }
    let path = &world.module(module).path;
    let names = path.get(3).is_some_and(|name| name == "names");
    Some((path.get(2)?, names))
}

/// What an instruction's declaration says of it (`asm.instr`).
pub(super) fn instruction(resolved: &Resolved, sigs: &Sigs, f: &FnSig) -> Option<t::Instruction> {
    let text = f.instruction.clone()?;
    let (arch, _) = arch_of(resolved, f.file)?;
    let label = label_parameter(&resolved.world, sigs, f);
    Some(t::Instruction {
        arch: arch.to_owned(),
        text,
        jump: label.map(|i| f.params[i].name.clone()),
    })
}

/// The register that a struct of `foundation::arch::<arch>::names` is.
pub(super) fn register(resolved: &Resolved, sigs: &Sigs, item: ItemId) -> Option<t::Register> {
    let it = resolved.world.item(item);
    let (arch, true) = arch_of(resolved, it.file)? else {
        return None;
    };
    let flag = sigs.impls_of.get(&item).into_iter().flatten().any(|i| {
        matches!(sigs.impls[i.0 as usize].interface, Some((Def::Item(interface), _))
            if resolved.world.item(interface).name == "Status")
    });
    Some(t::Register {
        arch: arch.to_owned(),
        name: it.name.to_lowercase(),
        flag,
    })
}

/// Whether a union says what a register holds.
pub(super) fn in_register(resolved: &Resolved, item: ItemId) -> bool {
    let file = resolved.world.item(item).file;
    matches!(arch_of(resolved, file), Some((_, false)))
}

impl<'a> Emit<'a> {
    /// The variant of a register's type that `Set` or `Unset` alone is, in
    /// the pattern, the value or the callee `p` (`asm.reg`).
    pub(super) fn register_variant(&self, p: Node<'_>, tok: Node<'_>) -> Option<Def> {
        let name = tok.text(self.text);
        if !matches!(name, "Set" | "Unset") {
            return None;
        }
        let types = |n: Node<'_>| self.body.exprs.get(&n.index()).copied();
        let ty = self.body.pats.get(&p.index()).copied();
        // a call's callee has no type of its own
        let ty = ty.or_else(|| types(p)).or_else(|| types(p.parent()?))?;
        let Kind::Adt(id, _) = self.view.kind(self.carrier(ty)) else {
            return None;
        };
        let world = &self.resolved.world;
        let of_a_register = world.in_arch(world.item(id).module);
        of_a_register.then(|| register_variant(self.sigs, id, name))?
    }

    /// What a register of type `ty` holds, `None` for any other type.
    fn register_holds(&self, ty: Ty) -> Option<Ty> {
        let Kind::Adt(item, _) = self.view.kind(ty) else {
            return None;
        };
        if !in_register(self.resolved, item) {
            return None;
        }
        let set = self.sigs.adts.get(&item)?.variants.iter();
        set.clone()
            .find(|v| v.name == SET)?
            .payload
            .first()
            .copied()
    }

    /// The struct of `names` that says which register a type is of.
    fn register_name(&self, ty: Ty) -> &'a str {
        if let Kind::Adt(_, args) = self.view.kind(ty)
            && let Some(&which) = self.view.list(args).first()
            && let Kind::Adt(name, _) = self.view.kind(which)
        {
            return &self.resolved.world.item(name).name;
        }
        "register"
    }

    /// The type of what an expression that names a register holds.
    pub(super) fn held_ty(&self, n: Node<'_>) -> Option<Ty> {
        self.register_holds(*self.body.exprs.get(&n.index())?)
    }

    /// What the register `register` holds, read at `n` (`asm.reg.read`).
    pub(super) fn held(&mut self, n: Node<'a>, register: Node<'a>, holds: Ty) -> R<t::Expr> {
        let ty = self.ty(n, holds)?;
        let register = Box::new(self.expr(register)?);
        let place = self.node_expr(n, ty, t::ExprKind::Held { register });
        let kind = t::ExprKind::Use {
            mode: t::UseMode::Copy,
            place: Box::new(place),
        };
        Ok(self.node_expr(n, ty, kind))
    }

    /// `r.get()` or `flags.carry.bool()` in asm code: the register that it
    /// reads, and what the register holds. A read of its lowest bytes is
    /// `narrowed`.
    pub(super) fn register_read(&self, n: Node<'a>) -> R<Option<(Node<'a>, Ty)>> {
        // a method that some declaration defines is a call
        if self.body.calls.contains_key(&n.index()) {
            return Ok(None);
        }
        let Some(register) = first_expr(n) else {
            return Ok(None);
        };
        let Some(holds) = self.held_ty(register) else {
            return Ok(None);
        };
        let read = self.body.exprs.get(&n.index()).copied();
        if read != Some(holds) && self.narrower(read).is_none() {
            return unsupported(n, "reading a part of a register");
        }
        Ok(Some((register, holds)))
    }

    /// The unsigned type that `read` is, and how many bits it has where it
    /// is smaller than a general register.
    fn narrower(&self, read: Option<Ty>) -> Option<Option<u32>> {
        match self.view.kind(read?) {
            Kind::Int(IntTy::U8) => Some(Some(8)),
            Kind::Int(IntTy::U16) => Some(Some(16)),
            Kind::Int(IntTy::U32) => Some(Some(32)),
            Kind::Int(IntTy::U64 | IntTy::Usize) => Some(None),
            _ => None,
        }
    }

    /// The input `a` of an instruction that is a part of a register or an
    /// address, for a parameter of type `formal` (`asm.operand`). `None`: it
    /// is an argument like any other.
    pub(super) fn part_or_address(&mut self, a: Node<'a>, formal: Ty) -> R<Option<t::Expr>> {
        if let Kind::Adt(id, _) = self.view.kind(formal)
            && self.resolved.world.is_address(id)
        {
            let Some(address) = self.address(a)? else {
                return Ok(None);
            };
            let ty = self.ty(a, formal)?;
            let kind = t::ExprKind::Sum(Box::new(address));
            return Ok(Some(self.node_expr(a, ty, kind)));
        }
        // `rdi.mem(&x)` calls a method of a register too, and reads memory
        if Operand::of(a, self.text).is_some() {
            return Ok(None);
        }
        // a register alone gives all of its number, and a read some bits
        let alone = a.kind() == K::PathExpr;
        let (register, read) = if alone {
            (a, formal)
        } else {
            let Some((register, _)) = self.register_read(a)? else {
                return Ok(None);
            };
            (register, self.body.exprs[&a.index()])
        };
        let Some(holds) = self.held_ty(register) else {
            return Ok(None);
        };
        let Some(bits) = self.narrower(Some(read)).filter(|_| read != holds) else {
            return Ok(None);
        };
        let held = self.ty(a, holds)?;
        let register = Box::new(self.expr(register)?);
        let place = self.node_expr(a, held, t::ExprKind::Held { register });
        let kind = t::ExprKind::Part {
            register: Box::new(place),
            fits: alone && bits.is_some(),
        };
        let ty = self.ty(a, read)?;
        Ok(Some(self.node_expr(a, ty, kind)))
    }

    /// The read at `n` of a register that holds `holds`: all of it, or its
    /// lowest bytes, which are the number modulo a power of 2
    /// (`asm.reg.read`).
    pub(super) fn narrowed(
        &mut self,
        n: Node<'a>,
        register: Node<'a>,
        holds: Ty,
    ) -> R<t::ExprKind> {
        let mut value = self.held(n, register, holds)?;
        let read = self.body.exprs.get(&n.index()).copied();
        if read == Some(holds) {
            return Ok(value.kind);
        }
        if let Some(Some(bits)) = self.narrower(read) {
            let ty = value.ty;
            let modulus = t::ExprKind::Lit(t::Lit::Int((1u64 << bits).to_string()));
            let modulus = self.node_expr(n, ty, modulus);
            let low = t::ExprKind::Prim {
                op: t::PrimOp::Rem,
                args: vec![value, modulus],
                proof: None,
            };
            value = self.node_expr(n, ty, low);
        }
        Ok(t::ExprKind::Cast {
            value: Box::new(value),
            proof: None,
        })
    }

    /// `asm x86_64 [rax = e] { .. }`. The inputs come first: in them no
    /// register has a name.
    pub(super) fn asm_block(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (Some(arch), Some(body)) = (n.child(K::Ident), n.child(K::Block)) else {
            return unsupported(n, "an `asm` block with a part missing");
        };
        let mut inputs = Vec::new();
        for input in n.child(K::AsmInputs).into_iter().flat_map(|l| l.children()) {
            if input.kind() != K::AsmInput {
                continue;
            }
            let (Some(name), Some(value)) = (input.child(K::Ident), first_expr(input)) else {
                return unsupported(input, "an input with a part missing");
            };
            let value = match self.pointer_input(value)? {
                Some(address) => address,
                None => self.input(value)?,
            };
            let register = self.register_local(name)?;
            let ty = self.locals[register.0 as usize].ty;
            let set = t::ExprKind::Variant {
                variant: SET.to_owned(),
                fields: vec![value],
            };
            inputs.push((register, self.node_expr(input, ty, set)));
        }
        let mut new = Vec::new();
        for token in self.registers_in(body) {
            if !self.local_index.contains_key(&token) {
                new.push(self.register_local(self.node(token))?);
            }
        }
        let given = inputs.iter().map(|(register, _)| *register);
        let named: Vec<t::LocalId> = given.chain(new.iter().copied()).collect();
        new.extend(self.implied_registers(body, &named)?);
        let mut block = self.block(body)?;
        // an instruction at the end is a statement like the others
        if let Some(tail) = block
            .tail
            .take_if(|t| matches!(t.kind, t::ExprKind::Call { .. } | t::ExprKind::Jump(_)))
        {
            block.stmts.push(t::Stmt::Expr(*tail));
        }
        self.label_paths(&mut block)?;
        let mut kept = Vec::new();
        if block.tail.is_some()
            && let Some(tail) = body.children().filter(|c| !c.is_token()).last()
        {
            self.leaves_no_register(tail)?;
            kept = self.registers_kept(tail);
        }
        Ok(t::ExprKind::Asm(Box::new(t::Asm {
            arch: arch.text(self.text).to_owned(),
            inputs,
            new,
            kept,
            body: block,
        })))
    }

    /// The value of an input, of a pointer its address (`asm.input`).
    fn input(&mut self, n: Node<'a>) -> R<t::Expr> {
        let value = self.value(n)?;
        let ty = self.body.exprs.get(&n.index());
        if !ty.is_some_and(|ty| self.is_pointer(*ty)) {
            return Ok(value);
        }
        let ty = self.intern(t::Ty::Int(t::IntTy::U64));
        let pointer = Box::new(value);
        Ok(self.node_expr(n, ty, t::ExprKind::PointerAddress { pointer }))
    }

    /// Whether a type is `Ptr<T>` or `Option<Ptr<T>>`.
    fn is_pointer(&self, ty: Ty) -> bool {
        let pointer = |ty| matches!(self.view.kind(ty), Kind::Std(Std::Ptr, _));
        pointer(ty)
            || matches!(self.view.kind(ty), Kind::Adt(id, args)
                if self.resolved.world.lang_item("option") == Some(id)
                    && self.view.list(args).first().is_some_and(|held| pointer(*held)))
    }

    /// `r.ptr(q)`, a pointer that leaves an asm block (`asm.reg.read`).
    pub(super) fn pointer_at(&mut self, n: Node<'a>) -> R<Option<t::ExprKind>> {
        if self.body.calls.contains_key(&n.index())
            || method(n).is_none_or(|name| name.text(self.text) != "ptr")
        {
            return Ok(None);
        }
        let Some(register) = first_expr(n) else {
            return Ok(None);
        };
        let Some(holds) = self.held_ty(register) else {
            return Ok(None);
        };
        let Some(named) = n
            .child(K::Args)
            .and_then(|args| exprs(args).first().copied())
        else {
            return unsupported(n, "a pointer that is not named");
        };
        let held = self.ty(register, holds)?;
        let of = Box::new(self.expr(register)?);
        let register = self.node_expr(register, held, t::ExprKind::Held { register: of });
        let was = std::mem::replace(&mut self.logic, true);
        let pointer = self.term(named);
        self.logic = was;
        Ok(Some(t::ExprKind::PointerAt {
            register: Box::new(register),
            pointer: Box::new(pointer?),
        }))
    }

    /// The registers that an instruction under `body` takes by its `needs`
    /// (`asm.instr.needs`) and that the block does not name, in the order
    /// in which they are first taken.
    fn implied_registers(&mut self, body: Node<'a>, named: &[t::LocalId]) -> R<Vec<t::LocalId>> {
        let mut known: Vec<t::TyId> = named.iter().map(|l| self.locals[l.0 as usize].ty).collect();
        let mut out = Vec::new();
        for i in body.index()..body.end_index() {
            let Some(call) = self.body.calls.get(&i) else {
                continue;
            };
            let f = &self.sigs.fns[call.function.0 as usize];
            if f.instruction.is_none() {
                continue;
            }
            for slot in f.needs.iter().filter_map(|n| n.permission) {
                let entry = f.contract_tys[slot].ty;
                if self.register_holds(entry).is_none() {
                    continue;
                }
                let at = self.node(i);
                let ty = self.ty(at, entry)?;
                if !known.contains(&ty) {
                    known.push(ty);
                    let name = self.register_name(entry).to_lowercase();
                    out.push(self.declare(at, &name, ty, true));
                }
            }
        }
        Ok(out)
    }

    pub(super) fn label_parameter(&self, f: &FnSig) -> Option<usize> {
        label_parameter(&self.resolved.world, self.sigs, f)
    }

    /// The label that the call at `n` jumps to, by the token that declares
    /// it, if it is a call of a jump (`asm.jump`).
    pub(super) fn label_of_jump(&self, n: Node<'a>) -> Option<Node<'a>> {
        let call = self.body.calls.get(&n.index())?;
        let at = self.label_parameter(&self.sigs.fns[call.function.0 as usize])?;
        let label = exprs(n.child(K::Args)?).get(at)?.child(K::Label)?;
        match self.def_at(label)? {
            Def::Local(l) => Some(self.node(l.decl)),
            _ => None,
        }
    }

    /// `jne('next) # (..)`: the entries of the label follow those of the
    /// instruction (`asm.label.facts`).
    pub(super) fn jump(&mut self, n: Node<'a>, label: Node<'a>) -> R<t::ExprKind> {
        let written = match &self.givens {
            Some((at, slots)) if *at == n.index() => slots.clone(),
            _ => Vec::new(),
        };
        let own = match self.body.calls.get(&n.index()) {
            Some(call) => self.sigs.fns[call.function.0 as usize].needs.len(),
            None => 0,
        };
        let kind = self.call(n)?;
        let never = self.expr_ty(n)?;
        let ty = match self.tys[never.0 as usize] {
            t::Ty::Never => never,
            // whether it jumps
            _ => self.intern(t::Ty::Bool),
        };
        let call = self.node_expr(n, ty, kind);
        let mut entries = Vec::new();
        for i in 0..label.parent().into_iter().flat_map(label_needs).count() {
            let given = written.get(own + i).copied().flatten();
            entries.push(match given.filter(|a| a.kind() != K::Hole) {
                Some(given) => t::Entry::Given(Box::new(self.expr(given)?)),
                None => t::Entry::Hole,
            });
        }
        Ok(t::ExprKind::Jump(Box::new(t::Jump {
            call,
            to: label.text(self.text).to_owned(),
            entries,
        })))
    }

    /// `'next: needs(h: @(P), ..)`. Where its paths split is known once the
    /// block's statements are.
    pub(super) fn label_statement(&mut self, s: Node<'a>) -> R<t::Stmt> {
        let Some(name) = s.child(K::Label) else {
            return unsupported(s, "a label with no name");
        };
        let mut needs = Vec::new();
        for entry in label_needs(s) {
            let Some(proof) = entry.proof_annotation() else {
                return unsupported(entry, "a label that asks for something other than a proof");
            };
            let ty = self.proof_ty(proof)?;
            let local = entry
                .child(K::Ident)
                .map(|h| self.declare(h, h.text(self.text), ty, false));
            needs.push(t::LoopGive { ty, local });
        }
        Ok(t::Stmt::Label(Box::new(t::Label {
            node: t::NodeId(name.index()),
            name: name.text(self.text).to_owned(),
            needs,
            branch: 0,
            paths: vec![],
        })))
    }

    /// Find where the paths to each label of asm code split
    /// (`asm.label.facts`).
    fn label_paths(&self, code: &mut t::Block) -> R<()> {
        let label_at = |name: &str| {
            let named = |s: &t::Stmt| matches!(s, t::Stmt::Label(l) if l.name == name);
            code.stmts.iter().position(named)
        };
        let mut steps = Vec::with_capacity(code.stmts.len());
        for s in &code.stmts {
            let e = match s {
                t::Stmt::Label(_) => {
                    steps.push(Step::Label);
                    continue;
                }
                t::Stmt::Expr(e) | t::Stmt::Let { init: Some(e), .. } => e,
                _ => {
                    steps.push(Step::Line);
                    continue;
                }
            };
            let always = self.tys[e.ty.0 as usize] == t::Ty::Never;
            steps.push(match &e.kind {
                t::ExprKind::Jump(jump) => match label_at(&jump.to) {
                    Some(to) => Step::Jump { to, always },
                    None => return unsupported(self.node(e.node.0), "a jump out of its block"),
                },
                _ if always => Step::End,
                _ => Step::Line,
            });
        }
        let flow = Flow::of(steps);
        for (i, s) in code.stmts.iter_mut().enumerate() {
            let t::Stmt::Label(label) = s else { continue };
            let Some(branch) = flow.branch(i) else {
                return unsupported(self.node(label.node.0), "a label that nothing reaches");
            };
            label.branch = branch as u32;
            label.paths = flow.paths(i).into_iter().map(|i| i as u32).collect();
        }
        Ok(())
    }

    /// `let acc = &mut rax;` in asm code: from here on `acc` is `rax`
    /// (`core.asm.code`). The type checker has seen that nothing uses the
    /// register by another name.
    pub(super) fn names_a_register(&mut self, s: Node<'a>) -> R<bool> {
        let Some((name, place, _)) = named_place(s) else {
            return Ok(false);
        };
        if self.logic || place.kind() != K::PathExpr || self.held_ty(place).is_none() {
            return Ok(false);
        }
        let register = last_segment(place).and_then(|t| match self.def_at(t)? {
            Def::Local(l) => self.local_index.get(&l.decl).copied(),
            _ => None,
        });
        let Some(register) = register else {
            return unsupported(place, "a name for this register");
        };
        self.local_index.insert(name.index(), register);
        Ok(true)
    }

    /// The registers named under `n`, each by the token that declares it, in
    /// the order of their first mention.
    fn registers_in(&self, n: Node<'a>) -> Vec<u32> {
        let mut out = Vec::new();
        for i in n.index()..n.end_index() {
            if let Some(Def::Local(l)) = self.def_at(self.node(i))
                && l.kind == LocalKind::Register
                && !out.contains(&l.decl)
            {
                out.push(l.decl);
            }
        }
        out
    }

    /// The registers that the value `n` of a block reads, by any name.
    fn registers_kept(&self, n: Node<'a>) -> Vec<t::LocalId> {
        let mut out = Vec::new();
        for i in n.index()..n.end_index() {
            let e = self.node(i);
            if e.kind() == K::PathExpr
                && self.held_ty(e).is_some()
                && let Some(Def::Local(l)) = last_segment(e).and_then(|t| self.def_at(t))
                && let Some(&register) = self.local_index.get(&l.decl)
                && !out.contains(&register)
            {
                out.push(register);
            }
        }
        out
    }

    fn register_local(&mut self, token: Node<'a>) -> R<t::LocalId> {
        let Some(local) = self.body.locals.get(&token.index()).copied() else {
            return Err(Unsupported::new(token.index(), "a register with no type"));
        };
        let ty = self.ty(token, local.ty)?;
        Ok(self.declare(token, token.text(self.text), ty, true))
    }

    /// A register stays in its block, so the value at the end reads it.
    fn leaves_no_register(&self, n: Node<'a>) -> R<()> {
        match n.kind() {
            K::ExprStmt | K::ParenExpr | K::TupleExpr | K::WithPerms => exprs(n)
                .into_iter()
                .try_for_each(|e| self.leaves_no_register(e)),
            K::PathExpr if self.held_ty(n).is_some() => {
                unsupported(n, "a register as the value of an `asm` block")
            }
            _ => Ok(()),
        }
    }
}
