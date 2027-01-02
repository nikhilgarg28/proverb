//! Memory behind an address (`asm.mem.address`, `asm.mem.right`): the
//! pointer of a place as an input of a block, and the operand `a.mem(&p)`.

use super::{BuiltinOp, Exp, Fcx, Origin, exprs, first_expr};
use crate::codes;
use crate::items::{AdtKind, FnSig, Mode};
use crate::ty::{IntTy, Kind, Std, Store, Ty};
use proverb_syntax::{Diagnostic, Kind as K, Node};

/// The method that a call names, by its token.
pub(crate) fn method<'r>(call: Node<'r>) -> Option<Node<'r>> {
    if call.kind() != K::MethodCall {
        return None;
    }
    call.children()
        .skip_while(|c| c.kind() != K::Dot)
        .find(|c| c.kind() == K::Ident)
}

/// For an instruction that loads or stores two neighbours, as `ldp` and `stp`
/// of aarch64 do: how many of them the constant in the address `parameter` may
/// count upwards. The instruction has room for 63 in its text, which has the
/// address of the first, so the second is at most 64 away.
pub(super) fn neighbours(f: &FnSig, parameter: &str) -> Option<i64> {
    let text = f.instruction.as_deref()?;
    matches!(text.split(' ').next(), Some("ldp" | "ldpsw" | "stp")).then_some(())?;
    let first = text.contains(&format!("{{{parameter}}}"));
    Some(if first { 63 } else { 64 })
}

/// The place `p` of `p.ptr()`.
pub(crate) fn pointed<'r>(e: Node<'r>, text: &proverb_syntax::SourceText) -> Option<Node<'r>> {
    let named = method(e)?.text(text) == "ptr";
    let empty = e.child(K::Args).is_none_or(|args| exprs(args).is_empty());
    (named && empty).then(|| first_expr(e))?
}

/// `b.index(r, k).at(n).mem(&p)`, as it is written.
pub(crate) struct Operand<'r> {
    /// The register `b`.
    pub(crate) base: Node<'r>,
    /// The calls from the base outwards, without `mem`, and the arguments of
    /// each.
    pub(crate) steps: Vec<(Node<'r>, Vec<Node<'r>>)>,
    /// What `mem` lends.
    pub(crate) lent: Option<Node<'r>>,
    /// `mem` has more arguments than that.
    surplus: bool,
}

impl<'r> Operand<'r> {
    /// The operand that `e` is, if it is a call of `mem` of some path. An
    /// address alone is one that lends nothing.
    pub(crate) fn of(e: Node<'r>, text: &proverb_syntax::SourceText) -> Option<Self> {
        let arguments = |call: Node<'r>| call.child(K::Args).map(exprs).unwrap_or_default();
        let (mut base, lent, surplus) = match method(e)?.text(text) {
            "mem" => {
                let given = arguments(e);
                (first_expr(e)?, given.first().copied(), given.len() > 1)
            }
            "at" | "index" => (e, None, false),
            _ => return None,
        };
        let mut steps = vec![];
        while let Some(name) = method(base) {
            steps.push((name, arguments(base)));
            base = first_expr(base)?;
        }
        steps.reverse();
        Some(Self {
            base: (base.kind() == K::PathExpr).then_some(base)?,
            steps,
            lent,
            surplus,
        })
    }

    /// The address that `e` is, a register alone included, if it lends
    /// nothing.
    pub(crate) fn address(e: Node<'r>, text: &proverb_syntax::SourceText) -> Option<Self> {
        if e.kind() == K::PathExpr {
            return Some(Self {
                base: e,
                steps: vec![],
                lent: None,
                surplus: false,
            });
        }
        Self::of(e, text).filter(|_| method(e).is_some_and(|m| m.text(text) != "mem"))
    }

    /// The register that `index` adds, with its scale.
    pub(crate) fn index(&self, text: &proverb_syntax::SourceText) -> Option<(Node<'r>, u64)> {
        let (_, args) = self.steps.iter().find(|(m, _)| m.text(text) == "index")?;
        let [register, scale] = args[..] else {
            return None;
        };
        Some((register, u64::try_from(constant(scale, text)?).ok()?))
    }

    /// The constant that `at` adds.
    pub(crate) fn offset(&self, text: &proverb_syntax::SourceText) -> Option<i64> {
        match self.steps.iter().find(|(m, _)| m.text(text) == "at") {
            Some((_, args)) => i64::try_from(constant(*args.first()?, text)?).ok(),
            None => Some(0),
        }
    }

    /// The place that `mem` lends, and whether by `&mut`.
    pub(crate) fn place(&self) -> Option<(Node<'r>, bool)> {
        let lent = self.lent.filter(|e| e.kind() == K::RefExpr)?;
        Some((first_expr(lent)?, lent.child(K::Mut).is_some()))
    }
}

/// The number that a literal is, with or without a sign.
fn constant(e: Node<'_>, text: &proverb_syntax::SourceText) -> Option<i128> {
    match e.kind() {
        K::ParenExpr => constant(first_expr(e)?, text),
        K::PrefixExpr if e.child(K::Minus).is_some() => {
            constant(first_expr(e)?, text)?.checked_neg()
        }
        K::Lit => {
            let number = e.child(K::Int)?.text(text);
            i128::try_from(super::integer_literal(number)?.0?).ok()
        }
        _ => None,
    }
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// `rdi = xs.ptr()`: the register gets the address of a place
    /// (`asm.input`). False for any other input.
    pub(super) fn asm_pointer(&mut self, e: Node<'r>) -> bool {
        let Some(place) = pointed(e, self.text) else {
            return false;
        };
        let ty = self.check_place(place, None, false);
        let ty = self.resolved_type(ty);
        if self.has_own_method(ty, "ptr") {
            return false;
        }
        if let Some(message) = self.without_address(place, ty) {
            self.no_address(place, message);
        }
        true
    }

    /// Why `place`, of type `ty`, has no address, if it has none.
    fn without_address(&mut self, place: Node<'r>, ty: Ty) -> Option<String> {
        let shown = place.text(self.text);
        if matches!(self.kind(ty), Kind::Error | Kind::Unknown) {
            None
        } else if !self.is_place(place) {
            Some(format!(
                "`{shown}` is a value, and only a place has an address"
            ))
        } else if self.register_holds(ty).is_some() {
            Some(format!("`{shown}` is a register, which has no address"))
        } else if self.logical_type(ty) {
            Some(format!(
                "`{shown}` is not there at run time, so it has no address"
            ))
        } else if self.no_bytes(ty) {
            Some(format!("`{shown}` has no bytes, so nothing points to it"))
        } else {
            None
        }
    }

    fn no_address(&mut self, place: Node<'r>, message: String) {
        self.report(Diagnostic::new(
            codes::ASM_CODE,
            message,
            place.span(),
            "has no address",
        ));
    }

    /// `place.ptr()` in logical code, of a place of type `ty`
    /// (`asm.mem.address`): a pointer to it, or to its elements.
    pub(super) fn pointer_term(&mut self, call: Node<'r>, place: Node<'r>, ty: Ty) -> Ty {
        let message = match self.without_address(place, ty) {
            Some(message) => Some(message),
            None => self.without_name(place),
        };
        if let Some(message) = message {
            self.no_address(place, message);
            return self.error_ty();
        }
        self.builtin_call(call, place, BuiltinOp::Pointer);
        let to = match self.kind(ty) {
            Kind::Array(elem, _) | Kind::Slice(elem) => elem,
            Kind::Str => self.mk(Kind::Int(IntTy::U8)),
            _ => ty,
        };
        let to = self.tys.mk_list(&[to]);
        self.mk(Kind::Std(Std::Ptr, to))
    }

    /// `operand!(s)` (`asm.operand.form`): how `s` stands in an instruction,
    /// for a register or a place in asm code, and for a parameter in the
    /// signature of an instruction.
    pub(super) fn operand_form(&mut self, n: Node<'r>) -> Ty {
        let Some(operand) = first_expr(n) else {
            return self.error_ty();
        };
        let declared = self.in_signature && self.f.instruction.is_some();
        if !declared && !self.asm_code {
            self.report(Diagnostic::new(
                codes::ASM_CODE,
                "`operand!` stands only in asm code and in the signature of an instruction",
                n.span(),
                "no operand of an instruction",
            ));
            return self.error_ty();
        }
        let ty = self.check_place(operand, None, false);
        let ty = self.resolved_type(ty);
        if matches!(self.kind(ty), Kind::Error | Kind::Unknown) {
            return self.error_ty();
        }
        let shown = operand.text(self.text);
        let message = if declared {
            let parameter = operand.kind() == K::PathExpr
                && (self.root(operand)).is_some_and(|(_, l)| l.origin == Origin::Param);
            (!parameter).then(|| format!("`{shown}` is no parameter of this instruction"))
        } else if self.register_holds(ty).is_some() {
            None
        } else if !self.is_place(operand) {
            Some(format!(
                "`{shown}` is a value, and `operand!` takes a register or a place in memory"
            ))
        } else {
            self.without_address(operand, ty)
                .or_else(|| self.without_name(operand))
        };
        if let Some(message) = message {
            self.report(Diagnostic::new(
                codes::ASM_CODE,
                message,
                operand.span(),
                "not an operand",
            ));
            return self.error_ty();
        }
        match self.cx.reader.std().operand_type() {
            Some(id) => {
                let none = self.tys.mk_list(&[]);
                self.mk(Kind::Adt(id, none))
            }
            None => self.unknown(),
        }
    }

    /// Why logical code can't name the address of `place`, if it can't: the
    /// address goes with the name of a variable or of a parameter that is
    /// lent, and with the way from it to a part.
    fn without_name(&mut self, place: Node<'r>) -> Option<String> {
        let shown = place.text(self.text);
        let mut e = place;
        let mut element = false;
        loop {
            match e.kind() {
                K::ParenExpr | K::FieldExpr => {}
                K::IndexExpr => {
                    if exprs(e).get(1).is_some_and(|i| i.kind() == K::RangeExpr) {
                        return Some(format!(
                            "the address of a range, `{shown}`, is not supported in proofs yet"
                        ));
                    }
                    element = true;
                }
                K::PathExpr => break,
                _ => {
                    return Some(format!(
                        "`{shown}` is reached by a call, and proofs can't name its address yet"
                    ));
                }
            }
            e = first_expr(e)?;
        }
        let Some((_, local)) = self.root(e) else {
            return Some(format!(
                "`{shown}` is no local variable, and proofs can't name its address yet"
            ));
        };
        let (name, mode, origin) = (local.name.clone(), local.mode, local.origin);
        match origin {
            Origin::Param | Origin::Receiver if self.f.logic => Some(format!(
                "`{name}` is a value that a logic fn takes, and only a place has an address"
            )),
            Origin::Result => Some(format!(
                "`{name}` is a result, and only a place has an address"
            )),
            Origin::Logic => Some(format!(
                "`{name}` is a name in logical code, and only a place has an address"
            )),
            Origin::Match => Some(format!(
                "`{name}` is what a pattern found, and proofs can't name its address yet"
            )),
            Origin::Param | Origin::Receiver if self.in_signature && mode == Mode::Val => Some(
                format!("`{name}` is passed by value, so the caller knows no address of it"),
            ),
            _ if self.in_signature && element => Some(format!(
                "the address of an element, `{shown}`, is not supported in a signature yet"
            )),
            _ => None,
        }
    }

    /// Whether a type is known to have no bytes, and is no array.
    fn no_bytes(&mut self, ty: Ty) -> bool {
        let ty = self.resolved_type(ty);
        if self.logical_type(ty) {
            return !matches!(self.kind(ty), Kind::Error | Kind::Unknown);
        }
        match self.kind(ty) {
            Kind::Never => true,
            Kind::Tuple(parts) => {
                let parts = self.tys.list(parts).to_vec();
                parts.into_iter().all(|part| self.no_bytes(part))
            }
            Kind::Adt(id, arguments) => {
                let arguments = self.tys.list(arguments).to_vec();
                let Some(adt) = self.cx.sigs.adts.get(&id) else {
                    return false;
                };
                if adt.kind != AdtKind::Struct {
                    return false;
                }
                let fields = adt.fields.iter().filter(|f| !f.logical);
                let fields: Vec<Ty> = fields.map(|f| f.ty).collect();
                fields.into_iter().all(|f| {
                    let field = self.tys.subst(f, &arguments);
                    self.no_bytes(field)
                })
            }
            _ => false,
        }
    }

    /// The memory operand that an argument in asm code is, and the argument
    /// without a mark of its own.
    pub(super) fn memory_operand(&mut self, a: Node<'r>) -> Option<Operand<'r>> {
        if !self.asm_code || self.logic {
            return None;
        }
        let marked = a.kind() == K::RefExpr;
        let operand = Operand::of(if marked { first_expr(a)? } else { a }, self.text)?;
        if !self.names_register(operand.base) {
            return None;
        }
        if marked {
            let mark = if a.child(K::Mut).is_some() {
                "&mut"
            } else {
                "&"
            };
            self.report(
                Diagnostic::new(
                    codes::ASM_CODE,
                    format!("a memory operand takes no `{mark}`: its borrow says it"),
                    a.span(),
                    "marked twice",
                )
                .help("write the address first, as in `rdi.mem(&mut x)`"),
            );
        }
        Some(operand)
    }

    /// The type of the operand `m`, for a parameter that takes a `formal`.
    /// `written`: the instruction may write it.
    pub(super) fn asm_memory_operand(
        &mut self,
        a: Node<'r>,
        m: &Operand<'r>,
        instruction: &str,
        mode: Mode,
        exp: Option<&Exp<'r>>,
    ) -> Ty {
        let formal = match exp {
            Some(e) => self.resolved_type(e.ty),
            None => self.unknown(),
        };
        if self.takes_address(formal) {
            self.address(m, formal);
            if method(a).is_some_and(|name| name.text(self.text) == "mem") {
                self.report(
                    Diagnostic::new(
                        codes::ASM_CODE,
                        format!("`{instruction}` takes an address, and reads no memory"),
                        a.span(),
                        "memory",
                    )
                    .help("leave out `.mem(..)`"),
                );
            }
            return formal;
        }
        let memory = self.asm_memory(formal);
        if mode != Mode::Val && memory.is_none() {
            self.report(Diagnostic::new(
                codes::MISMATCH,
                format!("`{instruction}` writes a register here, and this is memory"),
                a.span(),
                "not a register",
            ));
            return formal;
        }
        let holds = memory.unwrap_or(formal);
        self.address(m, holds);
        if m.surplus {
            self.report(
                Diagnostic::new(
                    codes::ASM_CODE,
                    "`mem` takes one argument, the place that it lends",
                    a.span(),
                    "more than one argument",
                )
                .help("lend one place, as in `rdi.mem(&x)`"),
            );
            return formal;
        }
        let Some((place, mutable)) = m.place() else {
            self.report(Diagnostic::new(
                codes::ASM_CODE,
                "this address gives no right to its memory: lend the place with `.mem(&..)`",
                a.span(),
                "whose memory is this?",
            ));
            return formal;
        };
        let written = mode == Mode::Mut;
        if mutable != written {
            let (does, mark) = if written {
                ("writes", "&mut ")
            } else {
                ("only reads", "&")
            };
            let shown = place.text(self.text);
            self.report(Diagnostic::new(
                codes::ASM_CODE,
                format!("`{instruction}` {does} this place: lend it as `{mark}{shown}`"),
                place.span(),
                "lent in another way",
            ));
        }
        let outside = std::mem::replace(&mut self.asm_place, true);
        let actual = self.check_place(place, None, mutable);
        self.asm_place = outside;
        self.asm_place_type(place, actual, holds, instruction, written);
        if mutable {
            self.require_mutable(place, "borrowed by `&mut`");
        }
        if mode == Mode::Val { formal } else { actual }
    }

    /// Whether an instruction's parameter takes an address as a number
    /// (`core.asm.addr`).
    pub(super) fn takes_address(&mut self, formal: Ty) -> bool {
        matches!(self.kind(formal), Kind::Adt(id, _) if self.cx.reader.std().is_address(id))
    }

    /// Whether the lent `place`, of type `actual`, is memory for a `holds`.
    fn asm_place_type(
        &mut self,
        place: Node<'r>,
        actual: Ty,
        holds: Ty,
        instruction: &str,
        written: bool,
    ) {
        let shown = place.text(self.text);
        if !self.is_place(place) || self.names_register(place) {
            self.report(Diagnostic::new(
                codes::MISMATCH,
                format!("`{shown}` is no place in memory"),
                place.span(),
                "not a place in memory",
            ));
            return;
        }
        let target = self.cx.sigs.target;
        // unsigned integers of one width have the same numbers
        // (`core.asm.mem.at`)
        let number = |kind| match kind {
            Kind::Int(int) if !int.signed() => Some(int.bits(target)),
            _ => None,
        };
        let has = self.resolved_type(actual);
        let width = number(self.kind(has));
        let pointer = self.is_pointer(has);
        // an instruction that reads a `u64` gets a pointer's address
        // (`core.asm.mem.ptr`)
        let address = pointer && !written && self.kind(holds) == Kind::Int(IntTy::U64);
        if (width.is_some() && width == number(self.kind(holds)))
            || address
            || self.unify(holds, actual)
        {
            return;
        }
        let bytes = |kind| match kind {
            Kind::Int(int) => Some(int.bits(target) / 8),
            Kind::Bool => Some(1),
            _ => None,
        };
        let does = if written { "writes" } else { "reads" };
        let size = if pointer {
            Some(8)
        } else {
            bytes(self.kind(actual))
        };
        let message = match (size, bytes(self.kind(holds))) {
            (Some(has), Some(takes)) if has != takes => {
                format!("`{shown}` has {has} bytes, and `{instruction}` {does} {takes}")
            }
            _ => {
                let (holds, actual) = (self.show(holds), self.show(actual));
                format!("`{instruction}` {does} a `{holds}`, and `{shown}` is a `{actual}`")
            }
        };
        let actual = self.show(actual);
        self.report(Diagnostic::new(
            codes::MISMATCH,
            message,
            place.span(),
            format!("this is `{actual}`"),
        ));
    }

    /// The address of an operand for a `holds`: registers that hold numbers,
    /// and constants that the instruction has room for.
    fn address(&mut self, m: &Operand<'r>, holds: Ty) {
        self.address_register(m.base);
        let arm = self.asm_arch == Some("aarch64");
        let names: Vec<&str> = m
            .steps
            .iter()
            .map(|(name, _)| name.text(self.text))
            .collect();
        for (i, (name, args)) in m.steps.iter().enumerate() {
            let complain = |this: &mut Self, at: Node<'r>, message: String| {
                this.report(Diagnostic::new(
                    codes::ASM_CODE,
                    message,
                    at.span(),
                    "no part of an address",
                ));
            };
            match (names[i], &args[..]) {
                ("index", &[register, scale]) if i == 0 => {
                    self.address_register(register);
                    let known = constant(scale, self.text);
                    let scales: &[i128] = if arm { &[1, 2, 4, 8, 16] } else { &[1, 2, 4, 8] };
                    if !known.is_some_and(|k| scales.contains(&k)) {
                        let shown = scale.text(self.text);
                        complain(
                            self,
                            scale,
                            format!("an index counts in steps of 1, 2, 4 or 8 bytes, not `{shown}`"),
                        );
                    }
                }
                ("at", &[by]) if i + 1 == names.len() => match constant(by, self.text) {
                    Some(n) if i32::try_from(n).is_ok() => {}
                    Some(n) => complain(self, by, format!("{n} does not fit in an address")),
                    None => complain(
                        self,
                        by,
                        "an address takes a constant here: use `.index(r, 1)` for a register"
                            .to_owned(),
                    ),
                },
                ("index" | "at", _) => complain(
                    self,
                    *name,
                    "an address is a register, then at most one `.index(r, k)`, then at most one `.at(n)`"
                        .to_owned(),
                ),
                (other, _) => complain(
                    self,
                    *name,
                    format!("an address has no `{other}`: it is written with `.index(r, k)` and `.at(n)`"),
                ),
            }
        }
        match self.asm_arch {
            Some("aarch64") => self.arm_address(m, holds),
            Some("riscv64") => self.riscv_address(m),
            _ => {}
        }
    }

    /// What a riscv64 load or store has room for: a constant of 12 bits.
    fn riscv_address(&mut self, m: &Operand<'r>) {
        let Some(offset) = m.offset(self.text) else {
            return;
        };
        let message = if m.index(self.text).is_some() {
            "an address has no register to add here: `add` makes it first".to_owned()
        } else if !(-2048..2048).contains(&offset) {
            format!("{offset} does not fit in an address")
        } else {
            return;
        };
        let at = m.steps.last().map_or(m.base, |(name, _)| *name);
        self.no_room(message, at);
    }

    fn no_room(&mut self, message: String, at: Node<'r>) {
        self.report(Diagnostic::new(
            codes::ASM_CODE,
            message,
            at.span(),
            "the instruction has no room for this",
        ));
    }

    /// What an aarch64 load or store of a `holds` has room for: a register
    /// that counts in bytes or in elements, or a constant. An instruction
    /// that takes an address has that of a load of 8 bytes.
    fn arm_address(&mut self, m: &Operand<'r>, holds: Ty) {
        let size = match self.kind(holds) {
            Kind::Int(int) => i64::from(int.bits(self.cx.sigs.target) / 8),
            _ if self.takes_address(holds) => 8,
            _ => return,
        };
        let index = m.index(self.text);
        let Some(offset) = m.offset(self.text) else {
            return;
        };
        let at = m.steps.last().map_or(m.base, |(name, _)| *name);
        if let Some(most) = self.asm_neighbours {
            if index.is_some() {
                let message =
                    "an address of two neighbours has no register to add: `add` makes it first";
                self.no_room(message.to_owned(), at);
            } else if offset % size != 0 || !(-64 * size..=most * size).contains(&offset) {
                self.no_room(
                    format!("{offset} does not fit in an address of two neighbours"),
                    at,
                );
            }
            return;
        }
        let message = if index.is_some() && offset != 0 {
            "an address has a register or a constant to add here, not both".to_owned()
        } else if let Some((_, scale)) = index
            && ![1, size as u64].contains(&scale)
        {
            format!("an index counts in steps of 1 or {size} bytes here, not {scale}")
        } else if !((-256..256).contains(&offset)
            || offset % size == 0 && (0..4096 * size).contains(&offset))
        {
            format!("{offset} does not fit in an address")
        } else {
            return;
        };
        self.no_room(message, at);
    }

    /// A register that is part of an address: a general one.
    fn address_register(&mut self, e: Node<'r>) {
        if !self.names_register(e) {
            let ty = self.check(e, None);
            if !matches!(self.kind(ty), Kind::Error) {
                self.report(Diagnostic::new(
                    codes::ASM_CODE,
                    "an address is made of registers and constants",
                    e.span(),
                    "not a register",
                ));
            }
            return;
        }
        let register = self.check(e, None);
        let holds = self.register_holds(register);
        if !holds.is_some_and(|ty| self.kind(ty) == Kind::Int(IntTy::U64)) {
            let shown = e.text(self.text);
            self.report(Diagnostic::new(
                codes::ASM_CODE,
                format!("`{shown}` holds no address"),
                e.span(),
                "not a general register",
            ));
        }
    }
}
