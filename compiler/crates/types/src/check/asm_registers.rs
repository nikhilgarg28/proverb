//! Where a register's type may stand (`asm.reg.only`): in code that runs, a
//! value of such a type is a register of an `asm` block and nothing else.

use super::{Fcx, Mode, Origin};
use crate::FnId;
use crate::codes;
use crate::items::{FnSig, GenericKind, Sigs};
use crate::record::{Dep, record};
use crate::ty::{Kind, Std, Store, Ty, View};
use proverb_resolve::{ItemId, World};
use proverb_syntax::{Diagnostic, Node, Span};
use std::collections::{BTreeSet, HashSet};

/// How deep the parts of a type are followed. Only a type that contains
/// itself at ever larger arguments goes deeper.
const DEPTH: usize = 32;

/// The types through which a register's type can come into another type
/// (`Dep::Derived(6)`). Programs that keep to the rule have none beyond the
/// registers' own, and so no type of theirs is looked into.
#[derive(Default)]
pub(crate) struct Registers {
    /// the structs, enums and unions with a part that names one
    pub(crate) named_by: BTreeSet<ItemId>,
    /// an associated type of some implementation names one
    pub(crate) projected: bool,
}

/// Whether a type is that of a register, by the module that declares it.
fn is_register(world: &World, sigs: &Sigs, id: ItemId) -> bool {
    world.in_arch(world.item(id).module)
        && (sigs.adts.get(&id)).is_some_and(|a| a.variants.iter().any(|v| v.name == "Set"))
}

/// Whether `ty`, as it is written, names a type for which `of` holds,
/// outside its logical parts.
fn names(i: View<'_>, ty: Ty, of: &impl Fn(ItemId) -> bool) -> bool {
    let all = |l| i.list(l).iter().any(|t| names(i, *t, of));
    match i.kind(ty) {
        Kind::Adt(id, args) => of(id) || all(args),
        Kind::Tuple(l) | Kind::Std(Std::Ptr, l) => all(l),
        Kind::Array(t, _) | Kind::Slice(t) => names(i, t, of),
        _ => false,
    }
}

impl Registers {
    pub(crate) fn new(world: &World, sigs: &Sigs) -> Self {
        let i = View {
            global: &sigs.interner,
            local: &sigs.interner,
        };
        let mut found = Registers::default();
        let runs: Vec<_> = (sigs.adts.iter())
            .filter(|(id, a)| !a.logical && !world.in_arch(world.item(**id).module))
            .collect();
        loop {
            let before = found.named_by.len();
            for (id, a) in &runs {
                let of = |id| found.named_by.contains(&id) || is_register(world, sigs, id);
                let fields = a.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
                let payloads = a.variants.iter().flat_map(|v| v.payload.iter().copied());
                if !found.named_by.contains(id) && fields.chain(payloads).any(|t| names(i, t, &of))
                {
                    found.named_by.insert(**id);
                }
            }
            if found.named_by.len() == before {
                break;
            }
        }
        let of = |id| found.named_by.contains(&id) || is_register(world, sigs, id);
        let projected = sigs.impls.iter().any(|imp| {
            let values = imp.associated.iter().filter_map(|a| a.value);
            let mut values = values.chain(imp.inherited.iter().map(|(_, ty)| *ty));
            values.any(|ty| names(i, ty, &of))
        });
        found.projected = projected;
        found
    }
}

impl<'c, 'r> Fcx<'c, 'r> {
    /// No parameter or result of a function that runs has a register's type,
    /// but for an instruction's.
    pub(super) fn register_types(&mut self) {
        let f = self.sig;
        if f.logic || f.erase || f.instruction.is_some() {
            return;
        }
        let params = f.params.iter().map(|p| (p.ty, p.span));
        let result = (f.ret, f.ret_span.unwrap_or(f.name_span));
        let world = &self.cx.reader.unrecorded().world;
        for (ty, span) in params.chain([result]).collect::<Vec<_>>() {
            if matches!(self.tys.kind(ty), Kind::Adt(id, _) if world.is_label(id)) {
                self.report(
                    Diagnostic::new(
                        codes::ASM_CODE,
                        "only an instruction takes a `Label`",
                        span,
                        "a label is a place in one `asm` block",
                    )
                    .help("write the block and its jumps in one function"),
                );
            }
            if self.contains_register(ty) {
                self.register_escapes(
                    span,
                    "a register's type stands only in the signature of an instruction and in logical code",
                );
            }
        }
    }

    /// No variable of code that runs has a register's type, and no function
    /// that runs is called at one. `calls` have their final types.
    pub(super) fn register_values(&mut self, calls: &[(u32, FnId, Vec<Ty>)]) {
        let f = self.sig;
        if f.logic || f.erase || f.instruction.is_some() {
            return;
        }
        let mut own: Vec<_> = (self.locals.values())
            .filter(|l| l.mode == Mode::Val && matches!(l.origin, Origin::Let | Origin::Match))
            .map(|l| (l.span, l.ty))
            .collect();
        own.sort_by_key(|(span, _)| span.start);
        for (span, ty) in own {
            let ty = self.final_type(ty);
            if self.contains_register(ty) {
                let name = &self.text[span.start as usize..span.end as usize];
                let message = format!("`{name}` would hold a register outside an `asm` block");
                self.register_escapes(span, &message);
            }
        }
        for (node, callee, arguments) in calls {
            let callee = &self.cx.sigs.fns[callee.0 as usize];
            if callee.logic || callee.erase || callee.instruction.is_some() {
                continue;
            }
            if self.takes_register(callee, arguments) {
                let span = self.cx.reader.node(self.file, *node).span();
                let message = format!(
                    "`{}` runs, and is called here at a register's type",
                    callee.name
                );
                self.register_escapes(span, &message);
            }
        }
    }

    /// Whether a type argument of a call holds a register, or an associated
    /// type that the callee names of one.
    fn takes_register(&mut self, callee: &FnSig, arguments: &[Ty]) -> bool {
        let types = callee.generics.iter().zip(arguments);
        for (_, ty) in types.filter(|(g, _)| g.kind != GenericKind::Logical) {
            if self.contains_register(*ty) {
                return true;
            }
        }
        let own = arguments.iter().any(|ty| self.names_a_register(*ty));
        (own || self.cx.registers.projected)
            && crate::items::projected(self.cx.sigs, callee)
                .into_iter()
                .any(|projection| {
                    let ty = self.tys.subst(projection, arguments);
                    let ty = self.final_type(ty);
                    self.contains_register(ty)
                })
    }

    /// A register's `Set` or `Unset` at `n`, as a value of code that runs.
    pub(super) fn register_made(&mut self, n: Node<'r>, id: ItemId) {
        if !self.logic && is_register(&self.cx.reader.unrecorded().world, self.cx.sigs, id) {
            self.register_escapes(n.span(), "code that runs makes no register");
        }
    }

    fn register_escapes(&mut self, span: Span, message: &str) {
        self.report(
            Diagnostic::new(
                codes::ASM_CODE,
                message,
                span,
                "a register is a place of an `asm` block",
            )
            .help("take a `u64` and give it to a block as an input: `asm x86_64 [rax = x] { .. }`"),
        );
    }

    /// Whether `ty`, as it is written, names a register's type or one that
    /// may hold a register.
    fn names_a_register(&self, ty: Ty) -> bool {
        let world = &self.cx.reader.unrecorded().world;
        let registers = self.cx.registers;
        let of = |id| registers.named_by.contains(&id) || is_register(world, self.cx.sigs, id);
        names(self.tys.view(), ty, &of)
    }

    /// Whether a value of this type holds a register at run time.
    pub(super) fn contains_register(&mut self, ty: Ty) -> bool {
        if matches!(
            self.tys.kind(ty),
            Kind::Int(_) | Kind::Bool | Kind::Float(_)
        ) {
            return false;
        }
        record(Dep::Derived(6));
        if !self.cx.registers.projected && !self.names_a_register(ty) {
            return false;
        }
        // the parts of every type in it are read
        record(Dep::Whole);
        self.holds_register(ty, 0, &mut HashSet::new())
    }

    fn holds_register(&mut self, ty: Ty, depth: usize, seen: &mut HashSet<Ty>) -> bool {
        let ty = self.final_type(ty);
        if self.register_holds(ty).is_some() || depth > DEPTH {
            return true;
        }
        if !seen.insert(ty) || self.logical_type(ty) {
            return false;
        }
        let parts = match self.kind(ty) {
            Kind::Adt(id, args) => {
                let Some(a) = self.cx.sigs.adts.get(&id) else {
                    return false;
                };
                let args = self.tys.list(args).to_vec();
                let fields = a.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
                let payloads = a.variants.iter().flat_map(|v| v.payload.iter().copied());
                let parts: Vec<Ty> = fields.chain(payloads).collect();
                parts
                    .into_iter()
                    .map(|t| self.tys.subst(t, &args))
                    .collect()
            }
            Kind::Tuple(l) | Kind::Std(Std::Ptr, l) => self.tys.list(l).to_vec(),
            Kind::Array(t, _) | Kind::Slice(t) => vec![t],
            _ => return false,
        };
        parts
            .into_iter()
            .any(|t| self.holds_register(t, depth + 1, seen))
    }
}
