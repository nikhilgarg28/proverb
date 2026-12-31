//! Const arguments and const parameters (`core.check.const`): a number
//! stands where a declaration has a const parameter and nowhere else. The
//! model is `Program.constsOk` (`CoreSpec.Kernel`).

use super::check::{Chk, int_width_ok};
use super::error::{CoreError, Rule};
use super::foreign::Foreign;
use super::functions::{Body, Functions};
use super::kernel::{Kernel, lead, usize_max};
use super::lookup::declared;
use super::naming::Table;
use super::values::{canonical, leads_to};
use super::{
    Arg, Callee, ConstAt, FnSig, Len, Operand, Program, RVal, Stmt, Target, Ty, TyParam, ValueArg,
    kinds_match,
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
    match o {
        Operand::FnAddr { g, types, .. } => type_arguments(g, types, f),
        Operand::Value(o) => f(Written::Ty(o.ty())),
        _ => {}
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
    /// What the check of a value reads of the program, made for the first.
    kernel: std::cell::OnceCell<Kernel<'p>>,
}

fn has_const(params: &[TyParam]) -> bool {
    params.iter().any(|q| q.r#const)
}

impl<'p> Consts<'p> {
    pub fn of(program: &'p Program) -> Self {
        Consts {
            max: usize_max(program.pointer_width.unwrap_or(64)),
            program,
            kernel: Default::default(),
        }
    }

    fn kernel(&self) -> &Kernel<'p> {
        self.kernel.get_or_init(|| Kernel::of_types(self.program))
    }

    /// The parameters of the struct or enum `name`, if it has a const one.
    fn declared(&self, name: &str) -> Option<&'p [TyParam]> {
        let params = match declared(&self.program.structs, name) {
            Some(d) => &d.type_params,
            None => &declared(&self.program.enums, name)?.type_params,
        };
        has_const(params).then_some(&**params)
    }

    /// `n` is a number that fits `usize`, a const parameter in scope or a
    /// constant (`Kernel.lenOk`).
    fn arg(&self, st: &mut Store, scope: &[TyParam], n: &Len) -> Result<(), Invalid> {
        let valid = match n {
            Len::Lit { n } => u128::from(*n) <= self.max,
            Len::Param { name } => scope.iter().any(|q| q.r#const && q.name == *name),
            Len::Named { at } => {
                return self.constant_of(st, scope, &super::named::usize_ty(self.program), at);
            }
        };
        valid.then_some(()).ok_or(Invalid::Const)
    }

    /// Check integer widths on the same walk as const arguments, including
    /// nested types (`constArgsOk`). Build the diagnostic at the declaration.
    fn ty(&self, st: &mut Store, scope: &[TyParam], t: &Ty) -> Result<(), Invalid> {
        let all = |st: &mut Store, ts: &[Ty]| ts.iter().try_for_each(|t| self.ty(st, scope, t));
        match t {
            Ty::Int { width, size, .. } => {
                if !int_width_ok(self.program.pointer_width.unwrap_or(64), *width, *size) {
                    return Err(Invalid::Width);
                }
            }
            Ty::Param { name } if scope.iter().any(|q| q.r#const && q.name == *name) => {
                return Err(Invalid::Const);
            }
            Ty::Const { .. } | Ty::Value { .. } => return Err(Invalid::Const),
            Ty::Array { elem, len } => {
                self.arg(st, scope, len)?;
                self.ty(st, scope, elem)?;
            }
            Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
                self.ty(st, scope, t)?;
            }
            Ty::Named { name, args, .. } => match self.declared(name) {
                Some(params) => {
                    let taken = |(q, t): (&TyParam, &Ty)| !q.r#const || q.takes(t);
                    if !kinds_match(params, args) || !params.iter().zip(args).all(taken) {
                        return Err(Invalid::Const);
                    }
                    args.iter().try_for_each(|t| self.argument(st, scope, t))?;
                }
                None => all(st, args)?,
            },
            Ty::Tuple { elems: ts, .. } | Ty::Assoc { args: ts, .. } => all(st, ts)?,
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                all(st, params)?;
                self.ty(st, scope, ret)?;
            }
            Ty::Any { binders, body, .. } => {
                for b in binders {
                    for e in &b.0 {
                        e.types().try_for_each(|t| self.ty(st, scope, t))?;
                    }
                }
                self.ty(st, scope, body)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn argument(&self, st: &mut Store, scope: &[TyParam], t: &Ty) -> Result<(), Invalid> {
        match t {
            Ty::Const { arg } => self.arg(st, scope, arg),
            Ty::Value { r#type, arg } => self.value(st, scope, r#type, arg),
            t => self.ty(st, scope, t),
        }
    }

    /// `arg` is an argument for a const parameter of the type `t`: a value of
    /// one, or a parameter in scope (`core.syntax.const.arg`,
    /// `Kernel.valueArgOk`).
    fn value(
        &self,
        st: &mut Store,
        scope: &[TyParam],
        t: &Ty,
        arg: &ValueArg,
    ) -> Result<(), Invalid> {
        let need = |ok: bool, rule, why| ok.then_some(()).ok_or(Invalid::Value(rule, why));
        let d = match arg {
            ValueArg::Param { name } => {
                let is = |q: &TyParam| q.name == *name && q.ty.as_deref() == Some(t);
                return need(
                    scope.iter().any(is),
                    Rule::SyntaxConstArg,
                    "an argument names no const parameter in scope of its type",
                );
            }
            ValueArg::Data { d } => d,
            ValueArg::Named { at } => return self.constant_of(st, scope, t, at),
        };
        need(
            self.kernel().value_type_ok(st, t),
            Rule::SyntaxConstArg,
            "the type of an argument may not be a const parameter's",
        )?;
        need(
            canonical(d),
            Rule::CheckConstArg,
            "an argument is not in the form that equal values share",
        )?;
        let value = self.kernel().argument(st, t, d);
        value.map_err(|why| Invalid::Value(Rule::SyntaxConstArg, why))?;
        Ok(())
    }

    /// A constant that an argument names is declared with the type `t` of its
    /// place, and is at arguments for its parameters whose bounds the
    /// evidence proves (`core.syntax.const.arg`, `core.check.evidence`,
    /// `Kernel.constAtOk`).
    fn constant_of(
        &self,
        st: &mut Store,
        scope: &[TyParam],
        t: &Ty,
        k: &ConstAt,
    ) -> Result<(), Invalid> {
        let need = |ok: bool, rule, why| ok.then_some(()).ok_or(Invalid::Value(rule, why));
        let Some(d) = declared(&self.program.constants, &k.name) else {
            return need(false, Rule::SyntaxConstArg, "an argument names no constant");
        };
        need(
            d.r#type == *t,
            Rule::SyntaxConstArg,
            "a constant has another type than its place",
        )?;
        let taken = |(q, t): (&TyParam, &Ty)| !q.r#const || q.takes(t);
        if !kinds_match(&d.type_params, &k.args) || !d.type_params.iter().zip(&k.args).all(taken) {
            return Err(Invalid::Const);
        }
        (k.args.iter()).try_for_each(|t| self.argument(st, scope, t))?;
        let under = self.kernel().scoped(scope.to_vec());
        need(
            under.proves_bounds(st, &d.type_params, &k.args, &k.evidence.0),
            Rule::CheckEvidence,
            "the evidence of a constant does not prove its bounds",
        )
    }

    /// [`Self::constant_of`] for a row of the table of values.
    pub(super) fn constant(
        &self,
        st: &mut Store,
        scope: &[TyParam],
        t: &Ty,
        k: &ConstAt,
    ) -> Chk<()> {
        let ok = self.constant_of(st, scope, t, k);
        ok.map_err(|e| e.at(&k.name))
    }

    /// The types of the const parameters of `decl` may be ones, and do not
    /// lead back to it (`core.syntax.const.arg`).
    fn parameter_types(&self, st: &mut Store, decl: &str, scope: &[TyParam]) -> Chk<()> {
        for q in scope {
            let Some(t) = &q.ty else { continue };
            let bad = |why: &str| {
                let detail = format!("the type of the const parameter {} {why}", q.name);
                Err(CoreError::new(Rule::SyntaxConstArg, detail).in_decl(decl))
            };
            if !q.r#const || !self.kernel().value_type_ok(st, t) {
                return bad("may not be one's");
            }
            self.ty(st, &[], t).map_err(|e| e.at(decl))?;
            if leads_to(self.program, t, decl) {
                return bad("leads back to it");
            }
        }
        Ok(())
    }

    /// The parameters of a declaration and the types `ts` it writes.
    fn declaration<'t>(
        &self,
        st: &mut Store,
        decl: &str,
        scope: &'t [TyParam],
        ts: impl IntoIterator<Item = &'t Ty>,
    ) -> Chk<()> {
        if scope.iter().any(|q| {
            let marked = q.maybe_linear || q.maybe_local || q.copy || q.phantom;
            q.r#const && (marked || q.any_level || !q.bounds.is_empty())
        }) {
            return Err(bad("a const parameter with a bound or a mark").in_decl(decl));
        }
        self.parameter_types(st, decl, scope)?;
        let bounds = scope
            .iter()
            .flat_map(|q| &q.bounds)
            .flat_map(|b| b.args.iter().chain(b.bindings.iter().map(|(_, t)| t)));
        bounds
            .chain(ts)
            .try_for_each(|t| self.ty(st, scope, t))
            .map_err(|e| e.at(decl))
    }

    /// The declaration in a row of the tables of types, traits,
    /// implementations and statics.
    pub fn row(&self, st: &mut Store, table: Table, i: usize) -> Chk<()> {
        let p = self.program;
        match table {
            Table::Struct => {
                let d = &p.structs[i];
                self.declaration(st, &d.name, &d.type_params, d.fields.iter().map(|f| &f.1))?;
                if let Some(n) = &d.align {
                    self.arg(st, &d.type_params, n).map_err(|e| e.at(&d.name))?;
                }
            }
            Table::Enum => {
                let d = &p.enums[i];
                let payloads = d.variants.iter().flat_map(|v| &v.1);
                self.declaration(st, &d.name, &d.type_params, payloads)?;
            }
            Table::Static => {
                if let Some(d) = p.statics.get(i) {
                    self.declaration(st, &d.name, &[], [&d.ty])?;
                }
            }
            Table::Trait => {
                let t = &p.traits[i];
                let lead = lead(st, t);
                self.declaration(st, &t.name, &lead, [])?;
                for (m, sig) in &t.members {
                    let decl = format!("{}::{m}", t.name);
                    let scope = [&*lead, &*sig.type_params].concat();
                    self.declaration(st, &decl, &scope, sig.signature_types())?;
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
                let head = std::iter::once(&i.ty).chain(&i.args);
                let types = head.chain(i.assoc_tys.iter().map(|(_, t)| t));
                self.declaration(st, decl, &i.type_params, types)?;
            }
            _ => {}
        }
        Ok(())
    }

    pub fn signature(&self, st: &mut Store, name: &str, sig: &FnSig) -> Chk<()> {
        self.declaration(st, name, &sig.type_params, sig.signature_types())
    }

    /// The body of a function with the type parameters `scope`. The
    /// caller adds the declaration's name.
    pub fn body(&self, st: &mut Store, scope: &[TyParam], body: &Stmt) -> Chk<()> {
        let mut result = Ok(());
        written(body, &mut |w| {
            if result.is_ok() {
                result = match w {
                    Written::Const(arg) => self.arg(st, scope, arg),
                    Written::Ty(t) | Written::Argument(_, _, t) => self.argument(st, scope, t),
                }
                .map_err(Invalid::into_error);
            }
        });
        result
    }
}

enum Invalid {
    Width,
    Const,
    Value(Rule, &'static str),
}

impl Invalid {
    fn into_error(self) -> CoreError {
        match self {
            Self::Width => {
                CoreError::new(Rule::SyntaxTypes, "invalid integer width for this target")
            }
            Self::Const => misplaced(),
            Self::Value(rule, why) => CoreError::new(rule, why),
        }
    }

    fn at(self, decl: &str) -> CoreError {
        self.into_error().in_decl(decl)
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
    st: &mut Store,
    p: &'p Program,
    functions: &Functions<'p>,
    bodies: impl IntoIterator<Item = Body<'p>>,
    error: CoreError,
) -> CoreError {
    let (consts, foreign) = (Consts::of(p), Foreign::of(p));
    let mut misplaced = None;
    for job in bodies.into_iter().filter(|job| !job.checked) {
        let (scope, body) = (&job.sig.type_params, job.body.read());
        if let Err(e) = consts.body(st, scope, &body) {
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
    let constants = p
        .constants
        .iter()
        .skip(base.map_or(0, |b| b.constants.len()));
    for d in constants {
        consts.declaration(st, &d.name, &d.type_params, [&d.r#type])?;
    }
    signatures_after(p, base).try_for_each(|(name, sig)| consts.signature(st, name, sig))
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
