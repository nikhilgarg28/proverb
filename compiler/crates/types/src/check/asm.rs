//! `asm` blocks (RFC 0121): registers as locals of the block, and what may
//! stand in asm code.
//!
//! Every instruction that asm code runs is one the program writes, so the
//! code in the braces is a list of calls of instructions, logical code, and
//! the block's value (`asm.code`). A register is an ordinary local of a
//! union type that `foundation::arch` declares. Whether it is `Set` where
//! it is read is a proof, which elaboration finds.

use super::{Exp, Fcx, Local, Mode, Origin, exprs, first_expr, last_segment, segments};
use crate::codes;
use crate::constants::NoValue;
use crate::items::{FnSig, Sigs};
use crate::ty::{IntTy, Kind, Std, Store, Ty};
use proverb_resolve::asm::Arch;
use proverb_resolve::{Def, ItemId, ItemKind, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// The methods that read a register, and the type each reads it as where
/// the name says one (`asm.reg.read`).
fn is_read(name: &str) -> bool {
    matches!(name, "get" | "read" | "bool" | "char" | "f32" | "f64")
        || IntTy::from_name(name).is_some()
}

/// The variant `name` of the register type `id`.
pub(crate) fn register_variant(sigs: &Sigs, id: ItemId, name: &str) -> Option<Def> {
    let variants = &sigs.adts.get(&id)?.variants;
    let at = variants.iter().position(|v| v.name == name)?;
    Some(Def::Variant(id, at as u32))
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// `asm x86_64 [rax = e] { .. }`.
    pub(super) fn asm_block(&mut self, n: Node<'r>, exp: Option<&Exp<'r>>) -> Ty {
        if self.logic {
            self.report(Diagnostic::new(
                codes::RUNTIME_CALL_IN_LOGIC,
                "an `asm` block runs, so it cannot be in logical code",
                n.span(),
                "code that runs",
            ));
            return self.error_ty();
        }
        // the inputs are ordinary code, before the block (`asm.input`)
        let inputs: Vec<Node<'r>> = n
            .child(K::AsmInputs)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|c| c.kind() == K::AsmInput)
            .collect();
        let arch = n
            .child(K::Ident)
            .and_then(|name| proverb_resolve::asm::arch(name.text(self.text)))
            .filter(|arch| self.cx.reader.std().arch_module(arch.name).is_some());
        let (Some(arch), Some(body)) = (arch, n.child(K::Block)) else {
            // reported where the names are looked up, or by the parser, and
            // nothing in it is checked (`asm.arch`)
            return self.error_ty();
        };
        for input in inputs {
            self.asm_input(arch, input);
        }
        self.registers(arch, body);
        self.labels_under_cfg(body);
        let outside = (self.asm_code, self.asm_arch);
        (self.asm_code, self.asm_arch) = (true, Some(arch.name));
        let ty = self.block(body, exp, false);
        (self.asm_code, self.asm_arch) = outside;
        ty
    }

    /// An `if` on `cfg!` has no label in its braces (`asm.code`).
    fn labels_under_cfg(&mut self, body: Node<'r>) {
        let mut depth = 0;
        for c in body.children() {
            match c.kind() {
                K::BranchOpen => depth += 1,
                K::BranchClose => depth -= 1,
                K::LabelStmt if depth > 0 => self.report(
                    Diagnostic::new(
                        codes::ASM_CODE,
                        "a label cannot stand in the braces of an `if`",
                        c.span(),
                        "only the block itself has labels",
                    )
                    .help("move the label out of the `if`, and give it a `#[cfg]`"),
                ),
                _ => {}
            }
        }
    }

    /// The instruction that stores a register, for a message.
    fn store_name(&self) -> &'static str {
        match self.asm_arch {
            Some("aarch64") => "str",
            Some("riscv64") => "sd",
            _ => "mov_mem",
        }
    }

    /// `rax = e` in the brackets: a `u64` for a general register.
    fn asm_input(&mut self, arch: &Arch, input: Node<'r>) {
        let (Some(name), Some(value)) = (input.child(K::Ident), first_expr(input)) else {
            return;
        };
        let pointer = self.asm_pointer(value);
        let found = if pointer {
            self.mk(Kind::Int(IntTy::U64))
        } else {
            self.check(value, None)
        };
        let register = self.register_local(arch, name);
        let holds = self.register_holds(register);
        let Some(holds) = holds else { return };
        if self.is_pointer(found) && self.kind(holds) == Kind::Int(IntTy::U64) {
            return;
        }
        // a literal, or anything else whose type is still open, is a `u64`
        if self.unify(holds, found) {
            return;
        }
        let shown = name.text(self.text);
        let written = value.text(self.text);
        let given = self.show(found);
        let mut d = Diagnostic::new(
            codes::MISMATCH,
            format!("an input of `{shown}` is a `u64` or a pointer: write `{written} as u64`"),
            value.span(),
            format!("this is `{given}`"),
        );
        if !matches!(self.kind(found), Kind::Int(_)) {
            d = d.help("compute a `u64` from it before the block");
        }
        self.report(d);
    }

    /// Bind the registers that asm code names, each at its first mention
    /// (`asm.reg`).
    fn registers(&mut self, arch: &Arch, body: Node<'r>) {
        for i in body.index()..body.end_index() {
            let node = self.cx.reader.node(self.file, i);
            if node.kind() == K::PathExpr
                && let [name] = segments(node)[..]
                && let Some(Def::Local(l)) = self.cx.reader.def(self.file, name.index())
                && l.kind == LocalKind::Register
                && !self.locals.contains_key(&l.decl)
            {
                let decl = self.cx.reader.node(self.file, l.decl);
                self.register_local(arch, decl);
            }
        }
    }

    /// The local that the register named at `decl` is, and its type.
    fn register_local(&mut self, arch: &Arch, decl: Node<'r>) -> Ty {
        let name = decl.text(self.text);
        let ty = match arch.register_type(name) {
            Some(shown) => match self.cx.reader.std().register_type(arch.name, &shown) {
                Some(id) => self.type_lowerer().alias(id, decl),
                None => {
                    self.report(
                        Diagnostic::new(
                            proverb_resolve::codes::NOT_YET,
                            format!("`{name}` is not supported in asm code yet"),
                            decl.span(),
                            "the compiler cannot use this register yet",
                        )
                        .note("the general registers are supported"),
                    );
                    self.error_ty()
                }
            },
            // no register of that name: reported by name lookup
            None => self.error_ty(),
        };
        self.locals.insert(
            decl.index(),
            Local {
                name: name.to_owned(),
                ty,
                mutable: true,
                mode: Mode::Val,
                span: decl.span(),
                deferred: false,
                origin: Origin::Register,
            },
        );
        ty
    }

    /// What a register of this type holds when it is `Set`.
    pub(super) fn register_holds(&mut self, register: Ty) -> Option<Ty> {
        let Kind::Adt(id, args) = self.kind(register) else {
            return None;
        };
        let adt = self.cx.sigs.adts.get(&id)?;
        let std = self.cx.reader.std();
        if std.is_memory(id) || !std.in_arch(self.cx.reader.item(id).module) {
            return None;
        }
        let set = adt.variants.iter().find(|v| v.name == "Set")?;
        let held = *set.payload.first()?;
        let args = self.tys.list(args).to_vec();
        Some(self.tys.subst(held, &args))
    }

    /// What the name at `tok` stands for where a value of type `ty` is
    /// expected: in asm code `Set` and `Unset` alone are the variants of a
    /// register's type, which only the types tell apart (`asm.reg`).
    pub(super) fn def_for(&mut self, tok: Node<'r>, ty: Option<Ty>) -> Option<Def> {
        let def = self.cx.reader.def(self.file, tok.index())?;
        let name = tok.text(self.text);
        if def != Def::Member || !self.asm_code || !matches!(name, "Set" | "Unset") {
            return Some(def);
        }
        let Some(ty) = ty else {
            return Some(def);
        };
        let id = match self.model_view(ty) {
            Some((id, ..)) => id,
            None => match self.kind(ty) {
                Kind::Adt(id, _) => id,
                _ => return Some(def),
            },
        };
        let sigs = self.cx.sigs;
        let reader = &self.cx.reader;
        let of_a_register = reader.std().in_arch(reader.item(id).module);
        let found = of_a_register.then(|| register_variant(sigs, id, name));
        Some(found.flatten().unwrap_or(def))
    }

    /// Reports `Set` or `Unset` alone where [`Self::def_for`] found no
    /// register's type expected. False for any other name.
    pub(super) fn no_register_here(&mut self, tok: Node<'r>) -> bool {
        let name = tok.text(self.text);
        let path = match tok.parent() {
            Some(p) if p.kind() == K::PathSeg => p.parent(),
            p => p,
        };
        let alone = self.cx.reader.def(self.file, tok.index()) == Some(Def::Member)
            && self.asm_code
            && matches!(name, "Set" | "Unset")
            && path.is_none_or(|p| p.child(K::ColonColon).is_none());
        if alone {
            self.report(
                Diagnostic::new(
                    codes::MISMATCH,
                    format!("`{name}` alone says what a register holds, and none is expected here"),
                    tok.span(),
                    "not known to be about a register",
                )
                .help(format!(
                    "write the register first, as in `rax === {name}{}`, or name the type, \
                     as in `Gpr::{name}{}`",
                    if name == "Set" { "(n)" } else { "" },
                    if name == "Set" { "(n)" } else { "" },
                )),
            );
        }
        alone
    }

    /// Whether an expression is the name of a register, or of an alias of
    /// one.
    pub(super) fn names_register(&mut self, e: Node<'r>) -> bool {
        e.kind() == K::PathExpr
            && match self.root(e).map(|(_, local)| local.ty) {
                Some(ty) => self.register_holds(ty).is_some(),
                None => false,
            }
    }

    /// Whether a statement of asm code, or the value at its end, may stand
    /// there: a call of an instruction, logical code or a value that
    /// leaves the block (`asm.code`). One error for a construct that may
    /// not is enough, so its types are not looked at then.
    pub(super) fn stands_in_asm(&mut self, e: Node<'r>, value: bool) -> bool {
        if !self.asm_code || self.logic {
            return true;
        }
        let before = self.diags.len();
        if value {
            self.asm_value(e);
        } else {
            self.asm_statement(e);
        }
        self.diags.len() == before
    }

    fn asm_statement(&mut self, e: Node<'r>) {
        match e.kind() {
            K::ParenExpr | K::WithPerms => {
                if let Some(inner) = first_expr(e) {
                    self.asm_statement(inner);
                }
            }
            K::CallExpr => self.asm_call(e),
            K::MethodCall => {
                let name = e
                    .children()
                    .skip_while(|c| c.kind() != K::Dot)
                    .find(|c| c.kind() == K::Ident)
                    .unwrap_or(e);
                self.not_an_instruction(name);
            }
            _ => self.asm_other(e),
        }
    }

    fn asm_call(&mut self, call: Node<'r>) {
        let Some(name) = first_expr(call).and_then(last_segment) else {
            return;
        };
        match self.cx.reader.def(self.file, name.index()) {
            Some(Def::Item(id)) if self.cx.reader.item(id).kind == ItemKind::Fn => {
                let allowed = self.cx.sigs.fn_of_item.get(&id).is_none_or(|fid| {
                    let f = &self.cx.sigs.fns[fid.0 as usize];
                    f.instruction.is_some() || f.logic || f.erase
                });
                if !allowed {
                    self.not_an_instruction(name);
                }
            }
            // the name is an error of its own
            None | Some(Def::Unresolved) => {}
            _ => self.not_an_instruction(name),
        }
    }

    fn not_an_instruction(&mut self, name: Node<'r>) {
        let shown = name.text(self.text);
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                format!("`{shown}` is not an instruction"),
                name.span(),
                "asm code calls only instructions",
            )
            .help("call it before or after the block"),
        );
    }

    /// The value of a block (`asm.block`): reads of registers, variables
    /// and proofs, alone or in a tuple.
    fn asm_value(&mut self, e: Node<'r>) {
        match e.kind() {
            K::ParenExpr | K::WithPerms | K::TupleExpr => {
                for part in exprs(e) {
                    self.asm_value(part);
                }
            }
            K::CallExpr => self.asm_call(e),
            // whether it reads a register is known with the types, where a
            // method of the program is refused (`runs_in_asm`)
            K::MethodCall if is_read(self.method_name(e)) || self.method_name(e) == "ptr" => {}
            K::MethodCall => self.asm_statement(e),
            K::PathExpr | K::Lit => {}
            K::FieldExpr => self.asm_part(e),
            _ => self.asm_other(e),
        }
    }

    /// `x.f.g`, which runs nothing only if `x` is a variable, or logical code.
    fn asm_part(&mut self, e: Node<'r>) {
        let mut root = e;
        while matches!(root.kind(), K::FieldExpr | K::ParenExpr)
            && let Some(inner) = first_expr(root)
        {
            root = inner;
        }
        if root.kind() != K::PathExpr {
            self.asm_statement(root);
        }
    }

    /// Refuse a call of a function that runs and is no instruction, wherever
    /// in asm code it stands (`asm.code`). `at` is its name.
    pub(super) fn runs_in_asm(&mut self, f: &FnSig, at: Node<'r>) -> bool {
        let runs = self.asm_arch.is_some()
            && !self.logic
            && !(f.instruction.is_some() || f.logic || f.erase);
        if runs {
            self.not_an_instruction(at);
        }
        runs
    }

    /// The value of a `let` in asm code that names what it proves: an
    /// instruction. False if it is anything else that runs. In the value of
    /// a logical variable `runs_in_asm` finds what runs.
    pub(super) fn asm_let_stands(&mut self, s: Node<'r>, init: Node<'r>) -> bool {
        if !self.asm_code || self.logic || s.child(K::PermBinds).is_none() {
            return true;
        }
        let before = self.diags.len();
        self.asm_statement(init);
        self.diags.len() == before
    }

    /// A construct that runs and is no instruction, or logical code.
    fn asm_other(&mut self, e: Node<'r>) {
        let message = match e.kind() {
            K::ProveExpr
            | K::UnfoldExpr
            | K::Hole
            | K::AssumeExpr
            | K::SnapExpr
            | K::OperandExpr
            | K::ModelExpr
            | K::QuantExpr
            | K::DecideExpr
            | K::ByExpr => return,
            K::AssignExpr => return self.asm_store(e),
            K::BinExpr | K::ChainExpr | K::PrefixExpr | K::CastExpr => {
                "asm code has no operators; compute this before the block".to_owned()
            }
            K::IfExpr => {
                "asm code has no `if`: compare with an instruction and jump to a label".to_owned()
            }
            K::MatchExpr => {
                "asm code has no `match`: compare with an instruction and jump to a label"
                    .to_owned()
            }
            K::LoopExpr | K::WhileExpr | K::ForExpr => {
                let word = match e.kind() {
                    K::LoopExpr => "loop",
                    K::WhileExpr => "while",
                    _ => "for",
                };
                format!("asm code has no `{word}`: put a label at its start and jump back to it")
            }
            K::ReturnExpr | K::BreakExpr | K::ContinueExpr | K::TryExpr => {
                "control leaves an `asm` block only at its end".to_owned()
            }
            K::Block => {
                "asm code has no blocks in braces: write the instructions in a row".to_owned()
            }
            K::AsmExpr => "an `asm` block cannot stand in asm code".to_owned(),
            K::ClosureExpr => "asm code makes no closure".to_owned(),
            K::UsingExpr => "asm code has no `using`: put the block inside it".to_owned(),
            _ => "asm code computes nothing by itself; compute this before the block".to_owned(),
        };
        self.report(Diagnostic::new(
            codes::ASM_CODE,
            message,
            e.span(),
            "not an instruction",
        ));
    }

    /// `x = e` in asm code.
    fn asm_store(&mut self, e: Node<'r>) {
        let parts = exprs(e);
        let [to, from] = parts[..] else { return };
        // a logical variable is assigned as in any code (`asm.proof`)
        if let Some(ty) = self.root(to).map(|(_, local)| local.ty)
            && self.logical_type(ty)
        {
            return;
        }
        let target = to.text(self.text);
        // the register that a read names stands for its value
        let value = self.read_of(from).unwrap_or(from).text(self.text);
        let message = if self.names_register(to) {
            format!(
                "asm code writes a register by an instruction: `mov(&mut {target}, {value})` copies one"
            )
        } else {
            let store = self.store_name();
            format!("a store is an instruction: write `{store}(&mut {target}, {value})`")
        };
        self.report(Diagnostic::new(
            codes::ASM_CODE,
            message,
            e.span(),
            "not an instruction",
        ));
    }

    /// The register that `r.get()`, or another read, reads.
    fn read_of(&mut self, e: Node<'r>) -> Option<Node<'r>> {
        if e.kind() != K::MethodCall {
            return None;
        }
        let register = first_expr(e)?;
        (is_read(self.method_name(e)) && self.names_register(register)).then_some(register)
    }

    /// The name of the method that a call names, or nothing.
    fn method_name(&self, call: Node<'r>) -> &'r str {
        call.children()
            .skip_while(|c| c.kind() != K::Dot)
            .find(|c| c.kind() == K::Ident)
            .map_or("", |name| name.text(self.text))
    }

    /// `asm.reg.only`: a `let` in asm code names a register by a borrow,
    /// declares stack data or binds logical code.
    pub(super) fn asm_let(&mut self, s: Node<'r>, init: Option<Node<'r>>, ty: Ty) {
        let Some(init) = init else { return };
        if self.logical_type(ty) || s.child(K::PermBinds).is_some() {
            return;
        }
        if super::asm_jump::statement_call(s).is_some_and(|call| self.jump_target(call).is_some()) {
            self.report(
                Diagnostic::new(
                    codes::ASM_CODE,
                    "the result of a jump is known at the next statement and at its label, and is no value",
                    init.span(),
                    "a jump",
                )
                .help(format!("write the jump alone: `{};`", init.text(self.text))),
            );
            return;
        }
        let name = s
            .child(K::IdentPat)
            .and_then(|p| p.child(K::Ident))
            .map_or("x", |name| name.text(self.text));
        let value = init.text(self.text);
        let message = if self.names_register(init) {
            format!(
                "`{name}` would be a register without a name: name `{value}` with `&`, or copy it with `mov`"
            )
        } else if let Some(place) = first_expr(init).filter(|_| init.kind() == K::RefExpr) {
            if self.names_register(place) || matches!(self.kind(ty), Kind::Error) {
                return;
            }
            format!(
                "`{name}` would name memory, and asm code names only registers: name the place before the block"
            )
        } else {
            let (ty, store) = (self.show(ty), self.store_name());
            format!(
                "a store is an instruction: declare `let mut {name}: {ty};` and write `{store}(&mut {name}, {value})`"
            )
        };
        self.report(Diagnostic::new(
            codes::ASM_CODE,
            message,
            init.span(),
            "not an instruction",
        ));
    }

    /// An argument of an instruction for a parameter taken by value: a
    /// register stands for what it holds, and nothing is computed
    /// (`asm.operand`). `None`: the ordinary rules say it all.
    pub(super) fn asm_operand(&mut self, a: Node<'r>, formal: Ty) -> Option<Ty> {
        if self.register_holds(formal).is_some() {
            return None;
        }
        if let Some(tok) = negative_literal(a) {
            return self.asm_negative(a, tok, formal);
        }
        let expected = self.zonk(formal);
        if let Some(value) = self.within().asm_constant(self.file, a, expected) {
            let was_asm = std::mem::replace(&mut self.asm_code, false);
            let before = self.diags.len();
            let read = self.check(
                a,
                Some(&Exp {
                    ty: formal,
                    why: None,
                }),
            );
            self.asm_code = was_asm;
            if self.diags.len() == before
                && let Err(NoValue::Stops(file, diag)) = value
                && file == self.file
                && a.span().start <= diag.primary.span.start
                && diag.primary.span.end <= a.span().end
            {
                self.report(*diag);
            }
            return Some(read);
        }
        match a.kind() {
            K::PathExpr if self.names_register(a) => {
                let register = self.check(a, None);
                let holds = self.register_holds(register)?;
                let part = matches!(
                    self.kind(formal),
                    Kind::Int(IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::Usize)
                );
                let smaller = part || self.takes_address(formal);
                let general = self.kind(holds) == Kind::Int(IntTy::U64);
                Some(if general && smaller { formal } else { holds })
            }
            K::MethodCall if self.read_of(a).is_some() => self.asm_read_operand(a, formal),
            // a pointer in memory is read as its address (`core.asm.mem.ptr`)
            K::PathExpr | K::FieldExpr | K::IndexExpr
                if self.kind(formal) == Kind::Int(IntTy::U64) && self.is_place(a) =>
            {
                let held = self.check(a, None);
                self.in_the_frame(a, formal, "&");
                Some(if self.is_pointer(held) { formal } else { held })
            }
            K::FieldExpr if !self.is_place(a) => {
                self.asm_part(a);
                let t = self.check(a, None);
                self.absorb(t);
                Some(formal)
            }
            // a method of the program is refused as what it is (`runs_in_asm`)
            K::MethodCall => {
                let before = self.diags.len();
                let t = self.check(a, None);
                self.absorb(t);
                if self.diags.len() == before {
                    self.asm_other(a);
                }
                Some(formal)
            }
            K::PathExpr | K::Lit | K::FieldExpr | K::IndexExpr | K::RefExpr | K::LabelExpr => None,
            // logical code, whose value no instruction takes
            K::SnapExpr | K::ModelExpr | K::OperandExpr => None,
            _ => {
                self.asm_other(a);
                let t = self.check(a, None);
                self.absorb(t);
                Some(formal)
            }
        }
    }

    /// `-n` as an input: for an unsigned type of `b` bits it is the number
    /// `2^b - n` (`asm.operand`). `None`: the ordinary rules say it all.
    fn asm_negative(&mut self, a: Node<'r>, tok: Node<'r>, formal: Ty) -> Option<Ty> {
        let Kind::Int(int) = self.kind(formal) else {
            return None;
        };
        let (n, suffix) = super::integer_literal(tok.text(self.text))?;
        if int.signed() || suffix.is_some_and(|s| s != super::Suffix::Int(int)) {
            return None;
        }
        // Lowering strips the parentheses and uses the type of `-n` itself.
        let mut operand = a;
        self.exprs.push((operand.index(), formal));
        while operand.kind() == K::ParenExpr {
            let Some(inner) = first_expr(operand) else {
                break;
            };
            operand = inner;
            self.exprs.push((operand.index(), formal));
        }
        // `2^b - n`, for an `n` from 1 to `2^b`
        let most = int.max(self.cx.sigs.target);
        if !n.is_some_and(|n| n != 0 && n - 1 <= most) {
            let (shown, bits) = (self.show(formal), int.bits(self.cx.sigs.target));
            self.report(
                Diagnostic::new(
                    codes::LITERAL_RANGE,
                    format!("`{}` has no form as a `{shown}`", a.text(self.text)),
                    a.span(),
                    format!("out of the range of `{shown}`"),
                )
                .note(format!(
                    "as an input of an instruction, `-n` is the `{shown}` that is 2^{bits} - n, for an `n` from 1 to 2^{bits}"
                )),
            );
        }
        Some(formal)
    }

    /// `r.u32()` as an input: a read of another integer type than the
    /// parameter's is not converted, but written in another way.
    fn asm_read_operand(&mut self, a: Node<'r>, formal: Ty) -> Option<Ty> {
        let read = self.check(a, None);
        let (Kind::Int(takes), Kind::Int(reads)) = (self.kind(formal), self.kind(read)) else {
            return Some(read);
        };
        if takes == reads {
            return Some(read);
        }
        let register = self.read_of(a)?.text(self.text);
        let (takes, reads) = (self.show(formal), self.show(read));
        let help = if takes == "u64" {
            format!("write `{register}`, the whole register")
        } else {
            format!("write `{register}.{takes}()`")
        };
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                format!("expected `{takes}`, found `{reads}`"),
                a.span(),
                format!("this is `{reads}`"),
            )
            .help(help),
        );
        Some(formal)
    }

    /// The type of the place in memory that an argument for a parameter of
    /// type `formal` is: `T` for a `Mem<T>` (`asm.operand.memory`).
    pub(super) fn asm_memory(&mut self, formal: Ty) -> Option<Ty> {
        match self.kind(formal) {
            Kind::Adt(id, args) if self.cx.reader.std().is_memory(id) => {
                self.tys.list(args).first().copied()
            }
            _ => None,
        }
    }

    /// `&mut s` for the place in memory that an instruction writes, which
    /// holds a value of type `ty`.
    pub(super) fn asm_written_place(&mut self, e: Node<'r>, ty: Ty, instruction: &str) -> Ty {
        let actual = self.check_place(e, None, true);
        let shown = e.text(self.text);
        if !self.is_place(e) || self.names_register(e) {
            self.report(Diagnostic::new(
                codes::MISMATCH,
                format!("`{instruction}` writes a place in memory, and `{shown}` is none"),
                e.span(),
                "not a place in memory",
            ));
            return actual;
        }
        self.require_mutable(e, "borrowed by `&mut`");
        self.in_the_frame(e, ty, "&mut ");
        if !self.unify(ty, actual) {
            let (ty, actual) = (self.show(ty), self.show(actual));
            self.report(Diagnostic::new(
                codes::MISMATCH,
                format!("`{instruction}` writes a `{ty}`, and `{shown}` is a `{actual}`"),
                e.span(),
                format!("this is `{actual}`"),
            ));
        }
        actual
    }

    /// An operand of an instruction that is a place, and no register, is one
    /// of the function's own (`asm.operand`). `lend`: how an instruction that
    /// reaches it by its address lends it.
    pub(super) fn in_the_frame(&mut self, e: Node<'r>, ty: Ty, lend: &str) {
        let own = self
            .root(e)
            .is_none_or(|(_, local)| local.mode == Mode::Val || local.origin == Origin::Register);
        if own || self.logical_type(ty) {
            return;
        }
        let shown = e.text(self.text);
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                format!("`{shown}` is borrowed, and an instruction names only the function's own variables"),
                e.span(),
                "not in the frame of this function",
            )
            .help(format!(
                "give the block its address, as in `[rdi = {shown}.ptr()]`, and write `rdi.mem({lend}{shown})`"
            )),
        );
    }

    /// `r.get()` as an operand or a value of asm code (`asm.reg.read`).
    pub(super) fn asm_read(&mut self, n: Node<'r>, name: &str, register: Ty) -> Option<Ty> {
        let holds = self.register_holds(register)?;
        if name != "ptr" && is_read(name) {
            let args = Self::args_of(n);
            if !args.is_empty() {
                self.report(
                    Diagnostic::new(
                        codes::WRONG_COUNT,
                        format!("`{name}` reads a register and takes no argument"),
                        n.child(K::Args).map_or(n.span(), |a| a.span()),
                        format!("{} given", args.len()),
                    )
                    .help(format!("write `.{name}()`")),
                );
                self.unchecked_args(&args);
                return Some(self.error_ty());
            }
        }
        if name == "get" {
            return Some(holds);
        }
        if name == "bool" {
            return Some(self.bool());
        }
        if name == "ptr" && self.kind(holds) == Kind::Int(IntTy::U64) {
            return Some(self.asm_pointer_at(n));
        }
        if let Some(int) = IntTy::from_name(name)
            && matches!(self.kind(holds), Kind::Int(_))
        {
            return Some(self.mk(Kind::Int(int)));
        }
        if !is_read(name) {
            return None;
        }
        self.report(Diagnostic::new(
            proverb_resolve::codes::NOT_YET,
            format!("reading a register by `{name}` is not supported yet"),
            n.span(),
            "the compiler cannot do this read yet",
        ));
        Some(self.error_ty())
    }

    /// `r.ptr(q)`: the pointer that the program names by the term `q`
    /// (`core.rval.ptr`).
    fn asm_pointer_at(&mut self, n: Node<'r>) -> Ty {
        let args = Self::args_of(n);
        let named = match args[..] {
            [q] => {
                let named = self.check(q, None);
                match self.kind(named) {
                    Kind::Std(Std::Snap, of) => Some(self.tys.at(of, 0)),
                    Kind::Error => return self.error_ty(),
                    _ => None,
                }
            }
            _ => {
                self.unchecked_args(&args);
                None
            }
        };
        if let Some(pointer) = named.filter(|t| self.is_pointer(*t)) {
            return pointer;
        }
        self.report(
            Diagnostic::new(
                codes::MISMATCH,
                "`ptr` takes the pointer whose address the register holds, as logical code names it",
                n.span(),
                "which pointer is this?",
            )
            .help("name it with `snap!`, as in `rax.ptr(snap!(p))`"),
        );
        self.error_ty()
    }

    /// Whether a type is `Ptr<T>` or `Option<Ptr<T>>`, a *pointer type*
    /// (`core.asm.mem.ptr`).
    pub(super) fn is_pointer(&mut self, ty: Ty) -> bool {
        let ty = self.resolved_type(ty);
        match self.kind(ty) {
            Kind::Std(Std::Ptr, _) => true,
            Kind::Adt(id, args) if self.cx.reader.std().lang_item("option") == Some(id) => {
                let held = self.tys.at(args, 0);
                matches!(self.kind(held), Kind::Std(Std::Ptr, _))
            }
            _ => false,
        }
    }

    /// A type whose values are not there at run time.
    pub(super) fn logical_type(&mut self, ty: Ty) -> bool {
        let ty = self.resolved_type(ty);
        match self.kind(ty) {
            Kind::Error | Kind::Unknown => true,
            Kind::Associated(interface, ..) => Some(interface) == self.cx.sigs.model_trait,
            Kind::Adt(id, _) => self.cx.sigs.adts.get(&id).is_some_and(|a| a.logical),
            kind => kind.logical(),
        }
    }

    /// An instruction called in ordinary code (`asm.instr`).
    pub(super) fn instruction_outside(&mut self, name: &str, at: Node<'r>) {
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                format!("`{name}` is an instruction, and is called only in an `asm` block"),
                at.span(),
                "called in ordinary code",
            )
            .help(format!("write `asm x86_64 {{ {name}(..); }}`")),
        );
    }

    /// An instruction used as a value: it has no address, since a call of
    /// it is the instruction itself (`asm.instr`).
    pub(super) fn instruction_as_value(&mut self, name: &str, at: Node<'r>) {
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                format!("an instruction has no address, so `{name}` is no value"),
                at.span(),
                "used as a value",
            )
            .help("pass a function whose body is an `asm` block with this instruction"),
        );
    }

    /// `#[instruction(..)]` stands on trusted functions of
    /// `foundation::arch` alone (`asm.instr`).
    pub(super) fn instruction_declared(&mut self, decl: Node<'r>) {
        if self.sig.instruction.is_none() {
            return;
        }
        let world = &self.cx.reader.unrecorded().world;
        if world.in_arch(world.file(self.file).module) {
            return;
        }
        let at = decl
            .children()
            .filter(|c| c.kind() == K::Attr)
            .find(|a| a.text(self.text).contains("instruction"))
            .map_or(self.sig.name_span, |a| a.span());
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                "only `foundation::arch` declares instructions",
                at,
                "declared elsewhere",
            )
            .note("what an instruction does is trusted, so all of them are in one place"),
        );
    }
}

/// The number that a `-` stands before, in `-16` or `(-16)`.
pub(crate) fn negative_literal(e: Node<'_>) -> Option<Node<'_>> {
    let e = super::unparen(e);
    if e.kind() != K::PrefixExpr {
        return None;
    }
    e.child(K::Minus)?;
    first_expr(e)?.child(K::Int)
}
