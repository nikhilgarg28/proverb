//! Const arguments and const parameters (`core.check.const`): a number
//! stands where a declaration has a const parameter and nowhere else. The
//! model is `Program.constsOk` (`CoreSpec.Kernel`).

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::functions::Functions;
use super::kernel::{lead, usize_max};
use super::{Arg, Callee, Len, Operand, Program, RVal, Stmt, Target, Ty, TyParam, kinds_match};
use crate::intern::FxMap;
use proverb_store::terms::Store;

/// What a body writes where a type or a const argument stands.
pub(super) enum Written<'t> {
    Ty(&'t Ty),
    /// The `usize`th type argument to the function named.
    Argument(&'t str, usize, &'t Ty),
    /// The length of `[o; n]`.
    Const(&'t Len),
}

impl<'t> Written<'t> {
    pub(super) fn ty(&self) -> Option<&'t Ty> {
        match self {
            Self::Ty(t) | Self::Argument(_, _, t) => Some(t),
            Self::Const(_) => None,
        }
    }
}

type Visit<'f, 't> = &'f mut dyn FnMut(Written<'t>);

fn type_arguments<'t>(callee: &'t str, types: &'t [Ty], f: Visit<'_, 't>) {
    for (i, t) in types.iter().enumerate() {
        f(Written::Argument(callee, i, t));
    }
}

fn operand<'t>(o: &'t Operand, f: Visit<'_, 't>) {
    if let Operand::FnAddr { g, types, .. } = o {
        type_arguments(g, types, f);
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
    match &t.callee {
        Callee::Fn { g } => type_arguments(g, &t.types, f),
        Callee::Member { args, .. } => {
            let types = t.types.iter().chain(args);
            types.for_each(|t| f(Written::Ty(t)));
        }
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
            if let Some(t) = w.ty() {
                f(t);
            }
        });
    }
}

/// What the check reads of a program.
struct Consts<'p> {
    /// `usize`'s largest value.
    max: u128,
    /// The parameters of each struct and enum that has a const one.
    declared: FxMap<&'p str, &'p [TyParam]>,
}

impl Consts<'_> {
    /// `n` is a number that fits `usize`, or a const parameter in scope.
    fn arg(&self, scope: &[TyParam], n: &Len) -> bool {
        match n {
            Len::Lit { n } => u128::from(*n) <= self.max,
            Len::Param { name } => scope.iter().any(|q| q.r#const && q.name == *name),
        }
    }

    /// A type of a declaration whose parameters are `scope` has const
    /// arguments where the declaration it names has const parameters and
    /// types where it has type parameters, and names each of its own
    /// parameters as what it is (`constArgsOk`).
    fn ty(&self, scope: &[TyParam], t: &Ty) -> bool {
        let all = |ts: &[Ty]| ts.iter().all(|t| self.ty(scope, t));
        match t {
            Ty::Param { name } => !scope.iter().any(|q| q.r#const && q.name == *name),
            Ty::Const { .. } => false,
            Ty::Array { elem, len } => self.arg(scope, len) && self.ty(scope, elem),
            Ty::Ptr { target: t } | Ty::Slice { elem: t } => self.ty(scope, t),
            Ty::Named { name, args, .. } => match self.declared.get(name.as_str()) {
                Some(params) => kinds_match(params, args) && self.args(scope, args),
                None => all(args),
            },
            Ty::Tuple { elems: ts, .. } | Ty::Assoc { args: ts, .. } => all(ts),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                all(params) && self.ty(scope, ret)
            }
            Ty::Any { binders, body, .. } => {
                binders.iter().all(|b| b.0.iter().all(|e| all(&e.1))) && self.ty(scope, body)
            }
            _ => true,
        }
    }

    /// The arguments of a type or a call.
    fn args(&self, scope: &[TyParam], ts: &[Ty]) -> bool {
        ts.iter().all(|t| match t {
            Ty::Const { arg } => self.arg(scope, arg),
            t => self.ty(scope, t),
        })
    }

    /// The parameters of a declaration and the types `ts` it writes.
    fn declaration<'t>(
        &self,
        decl: &str,
        scope: &[TyParam],
        ts: impl IntoIterator<Item = &'t Ty>,
    ) -> Chk<()> {
        if scope
            .iter()
            .any(|q| q.r#const && (!q.bounds.is_empty() || q.maybe_linear || q.copy || q.phantom))
        {
            return Err(bad("a const parameter with a bound or a mark").in_decl(decl));
        }
        let mut bounds = scope.iter().flat_map(|q| &q.bounds);
        let ok = bounds.all(|b| {
            let mut ts = b.args.iter().chain(b.bindings.iter().map(|(_, t)| t));
            ts.all(|t| self.ty(scope, t))
        }) && ts.into_iter().all(|t| self.ty(scope, t));
        match ok {
            true => Ok(()),
            false => Err(misplaced().in_decl(decl)),
        }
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
    let has = |params: &[TyParam]| params.iter().any(|q| q.r#const);
    let consts = Consts {
        max: usize_max(p.pointer_width.unwrap_or(64)),
        declared: (p.structs.iter().map(|d| (d.name.as_str(), &*d.type_params)))
            .chain(p.enums.iter().map(|d| (d.name.as_str(), &*d.type_params)))
            .filter(|(_, params)| has(params))
            .collect(),
    };
    let after = |n: fn(&Program) -> usize| base.map_or(0, n);
    for d in p.structs.iter().skip(after(|b| b.structs.len())) {
        consts.declaration(&d.name, &d.type_params, d.fields.iter().map(|f| &f.1))?;
        if (d.align.as_ref()).is_some_and(|n| !consts.arg(&d.type_params, n)) {
            return Err(misplaced().in_decl(&d.name));
        }
    }
    for d in p.enums.iter().skip(after(|b| b.enums.len())) {
        let payloads = d.variants.iter().flat_map(|v| &v.1);
        consts.declaration(&d.name, &d.type_params, payloads)?;
    }
    for d in p.statics.iter().skip(after(|b| b.statics.len())) {
        consts.declaration(&d.name, &[], [&d.ty])?;
    }
    for t in p.traits.iter().skip(after(|b| b.traits.len())) {
        let lead = lead(st, t);
        consts.declaration(&t.name, &lead, [])?;
        for (m, sig) in &t.members {
            let decl = format!("{}::{m}", t.name);
            let scope = [&*lead, &*sig.type_params].concat();
            consts.declaration(&decl, &scope, sig.signature_types())?;
            // a member table has one entry for a member, whatever its
            // arguments
            if has(&sig.type_params) {
                return Err(bad("a trait's member with a const parameter").in_decl(&decl));
            }
        }
    }
    for i in p.impls.iter().skip(after(|b| b.impls.len())) {
        let decl = i.members.first().map_or(&i.r#trait, |(_, f)| f);
        let head = std::iter::once(&i.ty).chain(&i.args);
        let types = head.chain(i.assoc_tys.iter().map(|(_, t)| t));
        consts.declaration(decl, &i.type_params, types)?;
    }
    let ordinary = p.fns.iter().skip(after(|b| b.fns.len()));
    let erased = p.erased_fns.iter().skip(after(|b| b.erased_fns.len()));
    let sigs = (ordinary.map(|(n, s)| (n, s))).chain(erased.map(|(n, (s, _))| (n, s)));
    for (name, sig) in sigs {
        consts.declaration(name, &sig.type_params, sig.signature_types())?;
    }
    for job in functions.jobs(base).filter(|job| !job.checked) {
        let scope = &job.sig.type_params;
        let mut ok = true;
        written(job.body, &mut |w| {
            ok = ok
                && match w {
                    Written::Ty(Ty::Const { arg })
                    | Written::Argument(_, _, Ty::Const { arg })
                    | Written::Const(arg) => consts.arg(scope, arg),
                    Written::Ty(t) | Written::Argument(_, _, t) => consts.ty(scope, t),
                }
        });
        if !ok {
            return Err(misplaced().in_decl(job.name));
        }
    }
    Ok(())
}
