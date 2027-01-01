//! Const arguments and const parameters (`core.check.const`): a number
//! stands where a declaration has a const parameter and nowhere else. The
//! model is `Program.constsOk` (`CoreSpec.Kernel`).

use super::check::Chk;
use super::error::{CoreError, Rule};
use super::foreign::Foreign;
use super::functions::{Body, Functions};
use super::kernel::{lead, usize_max};
use super::lookup::declared;
use super::naming::Table;
use super::{
    Arg, Bound, Callee, FnSig, Len, Operand, Program, RVal, Stmt, Target, Ty, TyParam, kinds_match,
};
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
    if let Operand::OffsetOf { record, .. } = o {
        f(Written::Ty(record));
    }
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
        written_here(s, f);
        s = match s {
            Stmt::Var { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::Enter { rest, .. }
            | Stmt::HoldCall { rest, .. }
            | Stmt::LetE { rest, .. }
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
            Stmt::OpenAny { body, .. } => body,
            Stmt::Ret { .. }
            | Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => return,
        };
    }
}

/// Only the annotations whose variables are in scope at this statement.
pub(super) fn written_here<'t>(s: &'t Stmt, f: Visit<'_, 't>) {
    match s {
        Stmt::Var { ty, .. } | Stmt::OpenAny { ty, .. } => f(Written::Ty(ty)),
        Stmt::Assign { r, .. } => right_side(r, f),
        Stmt::HoldCall {
            f: callee, args, ..
        } => {
            target(callee, f);
            arguments(args, f);
        }
        Stmt::Enter {
            f: callee, args, ..
        } => {
            target(callee, f);
            arguments(args, f);
        }
        Stmt::Ret { o, .. } => operand(o, f),
        _ => {}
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
            Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
                self.ty(scope, t)
            }
            Ty::Named { name, args, .. } => match self.declared(name) {
                Some(params) => kinds_match(params, args) && self.args(scope, args),
                None => all(args),
            },
            Ty::Tuple { elems, .. } => all(elems),
            Ty::Assoc { r#trait, args, .. } => match args.split_first() {
                Some((me, args)) => self.ty(scope, me) && self.applied(scope, r#trait, args),
                None => true,
            },
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                all(params) && self.ty(scope, ret)
            }
            Ty::Any { binders, body, .. } => {
                let mut bounds = binders.iter().flat_map(|b| &b.0);
                bounds.all(|super::AnyBound(i, args, fixed)| {
                    self.applied(scope, i, args) && fixed.iter().all(|(_, t)| self.ty(scope, t))
                }) && self.ty(scope, body)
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

    /// The arguments `args` of the trait `name` after the receiver: numbers
    /// for its const parameters and types for the others.
    fn applied(&self, scope: &[TyParam], name: &str, args: &[Ty]) -> bool {
        let of_their_kind = declared(&self.program.traits, name).is_none_or(|t| {
            // a trait without `param_decls` has type parameters only
            let r#const = |j: usize| t.param_decls.get(j).is_some_and(|q| q.r#const);
            let mut args = args.iter().enumerate();
            args.all(|(j, a)| r#const(j) == matches!(a, Ty::Const { .. }))
        });
        of_their_kind && self.args(scope, args)
    }

    fn bound(&self, scope: &[TyParam], b: &Bound) -> bool {
        self.applied(scope, &b.r#trait, &b.args)
            && b.bindings.iter().all(|(_, t)| self.ty(scope, t))
    }

    /// The parameters of a declaration and the types `ts` it writes.
    fn declaration<'t>(
        &self,
        decl: &str,
        scope: &[TyParam],
        ts: impl IntoIterator<Item = &'t Ty>,
    ) -> Chk<()> {
        if scope.iter().any(|q| {
            let marked = q.maybe_linear || q.maybe_local || q.copy || q.phantom;
            q.r#const && (marked || q.any_level || !q.bounds.is_empty())
        }) {
            return Err(bad("a const parameter with a bound or a mark").in_decl(decl));
        }
        let mut bounds = scope.iter().flat_map(|q| &q.bounds);
        let ok = bounds.all(|b| self.bound(scope, b)) && ts.into_iter().all(|t| self.ty(scope, t));
        match ok {
            true => Ok(()),
            false => Err(misplaced().in_decl(decl)),
        }
    }

    /// The declaration in a row of the tables of types, traits,
    /// implementations and statics.
    pub fn row(&self, st: &mut Store, table: Table, i: usize) -> Chk<()> {
        let p = self.program;
        match table {
            Table::Struct => {
                let d = &p.structs[i];
                self.declaration(&d.name, &d.type_params, d.fields.iter().map(|f| &f.1))?;
                if (d.align.as_ref()).is_some_and(|n| !self.arg(&d.type_params, n)) {
                    return Err(misplaced().in_decl(&d.name));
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
                let bounds = t.supers.iter().chain(&t.super_dicts);
                let mut bounds = bounds.chain(t.assoc_bounds.iter().map(|(_, b)| b));
                if !bounds.all(|b| self.bound(&lead, b)) {
                    return Err(misplaced().in_decl(&t.name));
                }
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
                let decl = i
                    .members
                    .first()
                    .map_or(i.r#trait.as_str(), |(_, f)| f.as_str());
                let types = std::iter::once(&i.ty).chain(i.assoc_tys.iter().map(|(_, t)| t));
                self.declaration(decl, &i.type_params, types)?;
                if !self.applied(&i.type_params, &i.r#trait, &i.args) {
                    return Err(misplaced().in_decl(decl));
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub fn signature(&self, name: &str, sig: &FnSig) -> Chk<()> {
        self.declaration(name, &sig.type_params, sig.signature_types())
    }

    /// The body of a function with the type parameters `scope`.
    pub fn body(&self, scope: &[TyParam], body: &Stmt) -> Chk<()> {
        let mut ok = true;
        written(body, &mut |w| {
            ok = ok
                && match w {
                    Written::Ty(Ty::Const { arg })
                    | Written::Argument(_, _, Ty::Const { arg })
                    | Written::Const(arg) => self.arg(scope, arg),
                    Written::Ty(t) | Written::Argument(_, _, t) => self.ty(scope, t),
                }
        });
        match ok {
            true => Ok(()),
            false => Err(misplaced()),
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

/// The error of a program whose check ended with `error`: the written
/// constants of `bodies`, and then where they have a foreign object, are
/// checked before anything else about them, so a misplaced one is reported
/// first. A check that succeeds has looked at both where it read each body.
pub(super) fn first_error<'p>(
    p: &'p Program,
    functions: &Functions<'p>,
    bodies: impl IntoIterator<Item = Body<'p>>,
    error: CoreError,
) -> CoreError {
    let (consts, foreign) = (Consts::of(p), Foreign::of(p));
    let mut misplaced = None;
    for job in bodies.into_iter().filter(|job| !job.checked) {
        let (scope, body) = (&job.sig.type_params, job.body.read());
        if let Err(e) = consts.body(scope, &body) {
            return e.in_decl(job.name);
        }
        if misplaced.is_none() {
            misplaced = foreign.body(functions, job.name, scope, &body).err();
        }
    }
    misplaced.unwrap_or(error)
}

/// `core.check.const` for every type that the declarations of the program
/// write, after those of the checked library `base` it extends. A const
/// parameter has no bounds and no marks, and a trait's member takes none.
/// What a body writes is checked with the body ([`Consts::body`]).
pub(super) fn consts_ok(st: &mut Store, p: &Program, base: Option<&Program>) -> Chk<()> {
    let consts = Consts::of(p);
    rows_after(p, base).try_for_each(|(table, i)| consts.row(st, table, i))?;
    signatures_after(p, base).try_for_each(|(name, sig)| consts.signature(name, sig))
}

/// The types, statics, traits and implementations the program declares after
/// those of `base`.
pub(super) fn rows_after(
    p: &Program,
    base: Option<&Program>,
) -> impl Iterator<Item = (Table, usize)> {
    let after = |n: fn(&Program) -> usize| base.map_or(0, n);
    [
        (Table::Struct, after(|b| b.structs.len())..p.structs.len()),
        (Table::Enum, after(|b| b.enums.len())..p.enums.len()),
        (Table::Static, after(|b| b.statics.len())..p.statics.len()),
        (Table::Trait, after(|b| b.traits.len())..p.traits.len()),
        (Table::Impl, after(|b| b.impls.len())..p.impls.len()),
    ]
    .into_iter()
    .flat_map(|(table, rows)| rows.map(move |i| (table, i)))
}

/// The signatures of the functions the program declares after those of
/// `base`.
pub(super) fn signatures_after<'p>(
    p: &'p Program,
    base: Option<&Program>,
) -> impl Iterator<Item = (&'p str, &'p FnSig)> {
    let after = |n: fn(&Program) -> usize| base.map_or(0, n);
    let ordinary = p.fns.iter().skip(after(|b| b.fns.len()));
    let erased = p.erased_fns.iter().skip(after(|b| b.erased_fns.len()));
    (ordinary.map(|(n, s)| (n.as_str(), s))).chain(erased.map(|(n, (s, _))| (n.as_str(), s)))
}
