//! Const arguments and const parameters (`core.check.const`): a number
//! stands where a declaration has a const parameter and nowhere else. The
//! model is `Program.constsOk` (`CoreSpec.Kernel`).

use super::check::{Chk, int_width_ok};
use super::error::{CoreError, Rule};
use super::functions::{Body, Functions};
use super::kernel::{lead, usize_max};
use super::lookup::declared;
use super::naming::Table;
use super::{
    Arg, Callee, FnSig, Len, Operand, Program, RVal, Stmt, Target, Ty, TyParam, kinds_match,
};
use proverb_store::terms::Store;

/// What a body writes where a type or a const argument stands.
pub(super) enum Written<'t> {
    Ty(&'t Ty),
    /// The length of `[o; n]`.
    Const(&'t Len),
}

type Visit<'f, 't> = &'f mut dyn FnMut(Written<'t>);

fn operand<'t>(o: &'t Operand, f: Visit<'_, 't>) {
    if let Operand::FnAddr { types, .. } = o {
        types.iter().for_each(|t| f(Written::Ty(t)));
    }
}

fn arguments<'t>(args: &'t [Arg], f: Visit<'_, 't>) {
    for arg in args {
        if let Arg::Val { o } = arg {
            operand(o, f);
        }
    }
}

fn target<'t>(t: &'t Target, f: Visit<'_, 't>) {
    t.types.iter().for_each(|t| f(Written::Ty(t)));
    if let Callee::Member { args, .. } = &t.callee {
        args.iter().for_each(|t| f(Written::Ty(t)));
    }
}

fn right_side<'t>(r: &'t RVal, f: Visit<'_, 't>) {
    match r {
        RVal::Use { o } | RVal::Replace { o, .. } => operand(o, f),
        RVal::Call {
            f: callee, args, ..
        } => {
            target(callee, f);
            arguments(args, f);
        }
        RVal::CallPtr { o, args } => {
            operand(o, f);
            arguments(args, f);
        }
        RVal::Struct { ty, fields, .. } => {
            f(Written::Ty(ty));
            fields.iter().for_each(|(_, o)| operand(o, f));
        }
        RVal::Variant { ty, fields: os, .. }
        | RVal::Array {
            elem: ty,
            elems: os,
        } => {
            f(Written::Ty(ty));
            os.iter().for_each(|o| operand(o, f));
        }
        RVal::Tuple { elems, ty, .. } => {
            ty.iter().for_each(|t| f(Written::Ty(t)));
            elems.iter().for_each(|o| operand(o, f));
        }
        RVal::Repeated { o, n } => {
            f(Written::Const(n));
            operand(o, f);
        }
        RVal::AnyMk {
            ty, witnesses, o, ..
        } => {
            f(Written::Ty(ty));
            witnesses.iter().for_each(|t| f(Written::Ty(t)));
            operand(o, f);
        }
        RVal::Transport { o, ty, .. } => {
            f(Written::Ty(ty));
            operand(o, f);
        }
        RVal::Term { .. } | RVal::Len { .. } => {}
    }
}

/// The types and lengths a body writes, in order (`stmtTys`).
pub(super) fn written<'t>(mut s: &'t Stmt, f: Visit<'_, 't>) {
    loop {
        s = match s {
            Stmt::Var { ty, rest, .. } => {
                f(Written::Ty(ty));
                rest
            }
            Stmt::Assign { r, rest, .. } => {
                right_side(r, f);
                rest
            }
            Stmt::LetE { rest, .. }
            | Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::Select { rest, .. }
            | Stmt::SelectVal { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Bind { rest, .. }
            | Stmt::Hold { rest, .. }
            | Stmt::Release { rest, .. } => rest,
            Stmt::HoldCall {
                f: callee,
                args,
                rest,
                ..
            } => {
                target(callee, f);
                arguments(args, f);
                rest
            }
            Stmt::Enter {
                f: callee, rest, ..
            } => {
                target(callee, f);
                rest
            }
            Stmt::Case { arms, .. } => {
                arms.iter().for_each(|a| written(&a.1.1, f));
                return;
            }
            Stmt::CasePlace { arms, .. } => {
                arms.iter().for_each(|a| written(&a.1, f));
                return;
            }
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                written(body, f);
                rest
            }
            Stmt::OpenAny { ty, body, .. } => {
                f(Written::Ty(ty));
                body
            }
            Stmt::Ret { o, .. } => return operand(o, f),
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => return,
        };
    }
}

impl Stmt {
    /// The types this body writes, in order.
    pub fn written_types<'t>(&'t self, f: &mut dyn FnMut(&'t Ty)) {
        written(self, &mut |w| {
            if let Written::Ty(t) = w {
                f(t);
            }
        });
    }
}

/// What the check reads of a program.
pub(super) struct Consts<'p> {
    /// `usize`'s largest value.
    max: u128,
    program: &'p Program,
}

fn has_const(params: &[TyParam]) -> bool {
    params.iter().any(|q| q.r#const)
}

impl<'p> Consts<'p> {
    pub fn of(program: &'p Program) -> Self {
        Consts {
            max: usize_max(program.pointer_width.unwrap_or(64)),
            program,
        }
    }

    /// The parameters of the struct or enum `name`, if it has a const one.
    fn declared(&self, name: &str) -> Option<&'p [TyParam]> {
        let params = match declared(&self.program.structs, name) {
            Some(d) => &d.type_params,
            None => &declared(&self.program.enums, name)?.type_params,
        };
        has_const(params).then_some(&**params)
    }

    /// `n` is a number that fits `usize`, or a const parameter in scope.
    fn arg(&self, scope: &[TyParam], n: &Len) -> Result<(), Invalid> {
        let valid = match n {
            Len::Lit { n } => u128::from(*n) <= self.max,
            Len::Param { name } => scope.iter().any(|q| q.r#const && q.name == *name),
        };
        valid.then_some(()).ok_or(Invalid::Const)
    }

    /// Check integer widths on the same walk as const arguments, including
    /// nested types (`constArgsOk`). Build the diagnostic at the declaration.
    fn ty(&self, scope: &[TyParam], t: &Ty) -> Result<(), Invalid> {
        let all = |ts: &[Ty]| ts.iter().try_for_each(|t| self.ty(scope, t));
        match t {
            Ty::Int { width, size, .. } => {
                if !int_width_ok(self.program.pointer_width.unwrap_or(64), *width, *size) {
                    return Err(Invalid::Width);
                }
            }
            Ty::Param { name } if scope.iter().any(|q| q.r#const && q.name == *name) => {
                return Err(Invalid::Const);
            }
            Ty::Const { .. } => return Err(Invalid::Const),
            Ty::Array { elem, len } => {
                self.arg(scope, len)?;
                self.ty(scope, elem)?;
            }
            Ty::Ptr { target: t } | Ty::Slice { elem: t } => self.ty(scope, t)?,
            Ty::Named { name, args, .. } => match self.declared(name) {
                Some(params) => {
                    if !kinds_match(params, args) {
                        return Err(Invalid::Const);
                    }
                    args.iter().try_for_each(|t| self.argument(scope, t))?;
                }
                None => all(args)?,
            },
            Ty::Tuple { elems: ts, .. } | Ty::Assoc { args: ts, .. } => all(ts)?,
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                all(params)?;
                self.ty(scope, ret)?;
            }
            Ty::Any { binders, body, .. } => {
                for b in binders {
                    for e in &b.0 {
                        all(&e.1)?;
                    }
                }
                self.ty(scope, body)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn argument(&self, scope: &[TyParam], t: &Ty) -> Result<(), Invalid> {
        match t {
            Ty::Const { arg } => self.arg(scope, arg),
            t => self.ty(scope, t),
        }
    }

    /// The parameters of a declaration and the types `ts` it writes.
    fn declaration<'t>(
        &self,
        decl: &str,
        scope: &'t [TyParam],
        ts: impl IntoIterator<Item = &'t Ty>,
    ) -> Chk<()> {
        if scope
            .iter()
            .any(|q| q.r#const && (!q.bounds.is_empty() || q.maybe_linear || q.copy || q.phantom))
        {
            return Err(bad("a const parameter with a bound or a mark").in_decl(decl));
        }
        let bounds = scope
            .iter()
            .flat_map(|q| &q.bounds)
            .flat_map(|b| b.args.iter().chain(b.bindings.iter().map(|(_, t)| t)));
        bounds
            .chain(ts)
            .try_for_each(|t| self.ty(scope, t))
            .map_err(|e| e.at(decl))
    }

    /// The declaration in a row of the tables of types, traits,
    /// implementations and statics.
    pub fn row(&self, st: &mut Store, table: Table, i: usize) -> Chk<()> {
        let p = self.program;
        match table {
            Table::Struct => {
                let d = &p.structs[i];
                self.declaration(&d.name, &d.type_params, d.fields.iter().map(|f| &f.1))?;
                if let Some(n) = &d.align {
                    self.arg(&d.type_params, n).map_err(|e| e.at(&d.name))?;
                }
            }
            Table::Enum => {
                let d = &p.enums[i];
                let payloads = d.variants.iter().flat_map(|v| &v.1);
                self.declaration(&d.name, &d.type_params, payloads)?;
            }
            Table::Static => {
                if let Some(d) = p.statics.get(i) {
                    self.declaration(&d.name, &[], [&d.ty])?;
                }
            }
            Table::Trait => {
                let t = &p.traits[i];
                let lead = lead(st, t);
                self.declaration(&t.name, &lead, [])?;
                for (m, sig) in &t.members {
                    let decl = format!("{}::{m}", t.name);
                    let scope = [&*lead, &*sig.type_params].concat();
                    self.declaration(&decl, &scope, sig.signature_types())?;
                    // a member table has one entry for a member, whatever
                    // its arguments
                    if has_const(&sig.type_params) {
                        return Err(bad("a trait's member with a const parameter").in_decl(&decl));
                    }
                }
            }
            Table::Impl => {
                let i = &p.impls[i];
                let decl = i.members.first().map_or(&i.r#trait, |(_, f)| f);
                let head = std::iter::once(&i.ty).chain(&i.args);
                let types = head.chain(i.assoc_tys.iter().map(|(_, t)| t));
                self.declaration(decl, &i.type_params, types)?;
            }
            _ => {}
        }
        Ok(())
    }

    pub fn signature(&self, name: &str, sig: &FnSig) -> Chk<()> {
        self.declaration(name, &sig.type_params, sig.signature_types())
    }

    pub fn body(&self, job: &Body<'_>) -> Chk<()> {
        let scope = &job.sig.type_params;
        let mut result = Ok(());
        written(job.body, &mut |w| {
            if result.is_ok() {
                result = match w {
                    Written::Const(arg) => self.arg(scope, arg),
                    Written::Ty(t) => self.argument(scope, t),
                };
            }
        });
        result.map_err(|e| e.at(job.name))
    }
}

enum Invalid {
    Width,
    Const,
}

impl Invalid {
    fn at(self, decl: &str) -> CoreError {
        match self {
            Self::Width => {
                CoreError::new(Rule::SyntaxTypes, "invalid integer width for this target")
            }
            Self::Const => misplaced(),
        }
        .in_decl(decl)
    }
}

fn bad(detail: &str) -> CoreError {
    CoreError::new(Rule::CheckConst, detail)
}

fn misplaced() -> CoreError {
    bad(
        "a const argument that is not a number that fits usize or a const parameter in scope, or that stands for a type",
    )
}

/// `core.check.const` for every type the program writes after those of the
/// checked library `base` it extends. A const parameter has no bounds and no
/// marks, and a trait's member takes none.
pub(super) fn consts_ok(
    functions: &Functions<'_>,
    st: &mut Store,
    p: &Program,
    base: Option<&Program>,
) -> Chk<()> {
    let consts = Consts::of(p);
    let after = |n: fn(&Program) -> usize| base.map_or(0, n);
    for (table, rows) in [
        (Table::Struct, after(|b| b.structs.len())..p.structs.len()),
        (Table::Enum, after(|b| b.enums.len())..p.enums.len()),
        (Table::Static, after(|b| b.statics.len())..p.statics.len()),
        (Table::Trait, after(|b| b.traits.len())..p.traits.len()),
        (Table::Impl, after(|b| b.impls.len())..p.impls.len()),
    ] {
        rows.into_iter()
            .try_for_each(|i| consts.row(st, table, i))?;
    }
    let ordinary = p.fns.iter().skip(after(|b| b.fns.len()));
    let erased = p.erased_fns.iter().skip(after(|b| b.erased_fns.len()));
    let sigs = (ordinary.map(|(n, s)| (n, s))).chain(erased.map(|(n, (s, _))| (n, s)));
    for (name, sig) in sigs {
        consts.signature(name, sig)?;
    }
    (functions.jobs(base).filter(|job| !job.checked)).try_for_each(|job| consts.body(&job))
}
