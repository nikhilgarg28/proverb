//! Constants as const arguments, `[u8; C::BLOCK]` (`core.syntax.const.arg`):
//! what they are at their arguments, by the program's table of values where
//! those are known (`core.check.const.value`), and else by their
//! declaration's term.

use super::any::ty_key;
use super::error::{CoreError, Rule};
use super::kernel::{
    Asked, Kernel, Walk, embed, evidence_for, fits_var, int_parts, numeral_le, usize_max,
};
use super::lookup::declared;
use super::terms::mk;
use super::{
    Const, ConstAt, Datum, FnResult, Len, LogicalTy, Name, Program, Tm, Ty, TyParam, ValueArg,
    any_binder_depth, const_types,
};
use crate::intern::FxSet;
use crate::layered::LayeredVec;
use proverb_store::terms::Store;

type Chk<T> = Result<T, CoreError>;

/// How often a constant's term may lead to another's (`Kernel.fuel`).
const DEPTH: usize = 64;

/// A constant at its arguments, without the evidence and the logical
/// arguments in them. Neither exists at run time, so one value serves them
/// all (`Kernel.constKey`).
pub(super) fn const_key(st: &Store, k: &ConstAt) -> String {
    let args: String = (k.args.iter())
        .map(|t| format!(" {}", super::any::bare_key(st, t)))
        .collect();
    format!("{}{args}", super::any::key_name(&k.name))
}

impl Ty {
    /// The type, in its normal form, is known: it names no parameter, no
    /// constant without a value and no type of the logic, whose terms may
    /// change where it is put to use (`Kernel.tyClosed`).
    pub(super) fn is_known(&self) -> bool {
        self.is_known_in(0)
    }

    /// `d` counts the trait value types around, whose binders are their own.
    fn is_known_in(&self, d: usize) -> bool {
        let all = |ts: &[Ty]| ts.iter().all(|t| t.is_known_in(d));
        let number = |n: &Len| matches!(n, Len::Lit { .. });
        match self {
            Ty::Param { name } => any_binder_depth(name).is_some_and(|k| k < d),
            Ty::Logical { .. } => false,
            Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
                t.is_known_in(d)
            }
            Ty::Array { elem, len } => elem.is_known_in(d) && number(len),
            Ty::Const { arg } => number(arg),
            Ty::Value { r#type, arg } => {
                r#type.is_known_in(d) && matches!(**arg, ValueArg::Data { .. })
            }
            Ty::Tuple { elems: ts, .. }
            | Ty::Named { args: ts, .. }
            | Ty::Assoc { args: ts, .. } => all(ts),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                ret.is_known_in(d) && all(params)
            }
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                let mut bounds = binders.iter().flat_map(|b| &b.0);
                logicals.is_empty()
                    && body.is_known_in(d + 1)
                    && bounds.all(|b| b.types().all(|t| t.is_known_in(d + 1)))
            }
            Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Str | Ty::Never => true,
        }
    }
}

/// The value that the program's table has for the constant `k`, whose
/// arguments are in their normal form (`Kernel.normConst`).
fn value_of<'p>(st: &Store, p: &'p Program, k: &ConstAt) -> Option<&'p Datum> {
    let mut rows = p.values_of(&k.name).peekable();
    rows.peek()?;
    let key = const_key(st, k);
    rows.find(|v| const_key(st, &v.r#const) == key)
        .map(|v| &v.value)
}

/// The length `n`, whose constant is at arguments in their normal form: its
/// number if the table has it (`Kernel.normLen`).
pub(super) fn valued_len(st: &Store, p: &Program, n: Len) -> Len {
    if let Len::Named { at } = &n
        && let Some(Datum::Const {
            c: Const::Int { value, .. },
        }) = value_of(st, p, at)
        && let Ok(n) = u64::try_from(value.magnitude())
        && !value.is_negative()
    {
        return Len::Lit { n };
    }
    n
}

/// The argument `a`, whose constant is at arguments in their normal form:
/// its value if the table has it (`Kernel.normValueArg`).
pub(super) fn valued_arg(
    st: &Store,
    p: &Program,
    a: std::sync::Arc<ValueArg>,
) -> std::sync::Arc<ValueArg> {
    match a.constant().and_then(|k| value_of(st, p, k)) {
        Some(d) => std::sync::Arc::new(ValueArg::Data { d: d.clone() }),
        None => a,
    }
}

/// Who knows what a constant without a value is: a kernel, by its
/// declaration's term. A resolver without one has only a text for it, which
/// names it whole, so two of them never pass for one another.
pub(super) trait ConstTerms {
    fn program(&self) -> &Program;
    fn normal(&self, st: &mut Store, t: &Ty) -> Ty;
    fn snapshot(&self, st: &mut Store, k: &ConstAt) -> Tm;

    fn width(&self) -> u32 {
        self.program().pointer_width.unwrap_or(64)
    }

    /// The two parts of the constant `k` of the type `usize`: its number, and
    /// the proof that it fits.
    fn number_part(&self, st: &mut Store, part: &str, k: &ConstAt) -> Tm {
        let Ok((domain, range)) = int_parts(self.width(), false) else {
            return mk::unrepresented(st, "a constant at this pointer width");
        };
        let (domain, range) = (embed(st, &domain), embed(st, &range));
        let value = self.snapshot(st, k);
        let part = mk::c(st, part, &[1, 0]);
        mk::apps(st, part, [domain, range, value])
    }

    fn normal_len(&self, st: &mut Store, n: &Len) -> Len {
        let n = n.map(|k| k.with_args(k.args.iter().map(|t| self.normal(st, t)).collect()));
        valued_len(st, self.program(), n)
    }

    /// A const argument's number (`Kernel.lenTm`).
    fn len_term(&self, st: &mut Store, n: &Len) -> Tm {
        match self.normal_len(st, n) {
            Len::Lit { n } => mk::nat(st, n),
            Len::Param { name } => mk::var(st, &name),
            Len::Named { at } => self.number_part(st, "PSigma.fst", &at),
        }
    }

    /// What a const parameter `a` replaced by the argument `n` puts for the
    /// variables of [`super::kernel::const_var_context`]
    /// (`Kernel.constVarTerms`).
    fn const_var_terms(&self, st: &mut Store, a: &str, n: &Len) -> [(String, Tm); 2] {
        let n = self.normal_len(st, n);
        let fits = match &n {
            Len::Lit { n } => embed(st, &numeral_le(u128::from(*n), usize_max(self.width()))),
            Len::Param { name } => mk::var(st, &fits_var(name)),
            Len::Named { at } => self.number_part(st, "PSigma.snd", at),
        };
        [(a.to_string(), self.len_term(st, &n)), (fits_var(a), fits)]
    }

    /// The snapshot of an argument for a const parameter of the type `t`
    /// (`Kernel.valueTerm`).
    fn value_term(&self, st: &mut Store, t: &Ty, a: &std::sync::Arc<ValueArg>) -> Tm {
        let a = a.map(|k| k.with_args(k.args.iter().map(|t| self.normal(st, t)).collect()));
        match &*valued_arg(st, self.program(), a) {
            ValueArg::Param { name } => mk::var(st, name),
            ValueArg::Data { d } => super::values::datum_term(st, t, d),
            ValueArg::Named { at } => self.snapshot(st, at),
        }
    }

    /// What the argument `t` puts for the variables of the const parameter
    /// `a`, or none where `t` is a type (`Kernel.argTerms`).
    fn arg_terms(&self, st: &mut Store, a: &str, t: &Ty) -> Option<Vec<(String, Tm)>> {
        match t {
            Ty::Const { arg } => Some(self.const_var_terms(st, a, arg).into()),
            Ty::Value { r#type, arg } => {
                Some(vec![(a.to_string(), self.value_term(st, r#type, arg))])
            }
            _ => None,
        }
    }
}

/// A constant that has no term here, by a text that no other one has.
pub(super) fn without_term(st: &mut Store, k: &ConstAt, why: &str) -> Tm {
    let args: String = k
        .args
        .iter()
        .map(|t| format!(" {}", ty_key(st, t)))
        .collect();
    let text = format!("the constant {}{args}, {why},", k.name);
    mk::unrepresented(st, &text)
}

/// A kernel, as what reads types under other type parameters asks it.
pub(super) trait Constants {
    fn snapshot_under(&self, st: &mut Store, scope: &[TyParam], k: &ConstAt) -> Tm;
}

impl Constants for Kernel<'_> {
    fn snapshot_under(&self, st: &mut Store, scope: &[TyParam], k: &ConstAt) -> Tm {
        match self.scope[..] == *scope {
            true => self.snapshot(st, k),
            false => self.scoped(scope.to_vec()).snapshot(st, k),
        }
    }
}

impl ConstTerms for Kernel<'_> {
    fn program(&self) -> &Program {
        self.program
    }

    fn normal(&self, st: &mut Store, t: &Ty) -> Ty {
        self.norm_ty(st, t)
    }

    /// The snapshot of a constant that the table has no value for. One whose
    /// arguments name no parameter has to be there
    /// (`core.check.const.value`): its declaration alone could lead back to
    /// it, through the size of a type (`Kernel.constTerm`).
    fn snapshot(&self, st: &mut Store, k: &ConstAt) -> Tm {
        if k.args.iter().all(Ty::is_known) {
            return without_term(st, k, "whose value here is not given");
        }
        self.const_unfolded(st, k)
    }
}

impl Kernel<'_> {
    /// The snapshot of the constant `k`: its declaration's term with the
    /// logical variables of its parameters replaced as its arguments and
    /// their evidence give them. A constant that needs itself has no term
    /// (`Kernel.constUnfolded`).
    pub(super) fn const_unfolded(&self, st: &mut Store, k: &ConstAt) -> Tm {
        let Some(d) = declared(&self.program.constants, &k.name) else {
            return without_term(st, k, "which is not declared");
        };
        let key = const_key(st, k);
        // in generic code no table gives the value, so the way back is cut
        // here
        if self.unfolding.len() >= DEPTH || self.unfolding.contains(&key) {
            return without_term(st, k, "which needs itself");
        }
        let under = self.unfolding(key);
        let types: Vec<(Name, Ty)> = (d.type_params.iter().map(|q| q.name))
            .zip(k.args.iter().cloned())
            .collect();
        let evs = evidence_for(&d.type_params, &k.evidence.0);
        let asked = Asked::by(|note| {
            d.value.any_var(st, note);
        });
        let terms = under.type_terms(st, Walk::TOP, &types, &d.type_params, true, &evs, &asked);
        d.value.subst(st, &terms)
    }
}

/// The type `usize` of `p`.
pub(super) fn usize_ty(p: &Program) -> Ty {
    Ty::Int {
        width: p.pointer_width.unwrap_or(64),
        signed: false,
        size: true,
    }
}

/// The logical arguments in `t`, outside its evidence
/// (`Kernel.logicalArgs`).
fn logical_args(t: &Ty, out: &mut Vec<Tm>) {
    let inner = t;
    let all = |ts: &[Ty], out: &mut Vec<Tm>| ts.iter().for_each(|t| logical_args(t, out));
    match t {
        Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
            logical_args(t, out)
        }
        Ty::Array { elem: t, .. } | Ty::Value { r#type: t, .. } => {
            logical_args(t, out);
            all(const_types(inner), out);
        }
        Ty::Const { .. } => all(const_types(inner), out),
        Ty::Tuple { elems, .. } => all(elems, out),
        Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
            out.extend(indices.iter().copied());
            all(args, out);
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            logical_args(ret, out);
            all(params, out);
        }
        Ty::Any { binders, body, .. } => {
            logical_args(body, out);
            let bounds = binders.iter().flat_map(|b| &b.0);
            (bounds.flat_map(|b| b.types())).for_each(|t| logical_args(t, out));
        }
        _ => {}
    }
}

fn eq(st: &mut Store, of: Tm, a: Tm, b: Tm) -> Tm {
    let eq = mk::c(st, "Eq", &[1]);
    mk::apps(st, eq, [of, a, b])
}

/// How many rows of a table a library has checked already.
fn checked<T: Clone>(rows: &LayeredVec<T>, library: bool) -> usize {
    if library { rows.layers().0.len() } else { 0 }
}

/// Each constant that a const argument may name has a type that such a
/// parameter may have, and its term is a snapshot of that type. The function
/// that computes it promises that value (`core.syntax.const.arg`,
/// `Kernel.Program.constantsOk`). `library` says that the program's library
/// was checked before.
pub(super) fn constants_ok(k: &Kernel<'_>, st: &mut Store, library: bool) -> Chk<()> {
    let p = k.program;
    let usize_ty = usize_ty(k.program);
    for d in p.constants.iter().skip(checked(&p.constants, library)) {
        let need = |ok: bool, why: &str| match ok {
            true => Ok(()),
            false => Err(CoreError::new(Rule::SyntaxConstArg, why).in_decl(&d.name)),
        };
        let same = p.constants.iter().filter(|c| c.name == d.name).count();
        need(same == 1, "two constants of one name")?;
        need(
            d.r#type == usize_ty || k.value_type_ok(st, &d.r#type),
            "the type of the constant may not be a const parameter's",
        )?;
        let under = k.scoped(d.type_params.to_vec());
        let image = under.image(st, &d.r#type);
        let is = LogicalTy::Ty { r#type: image };
        need(
            under.check(st, &[], &d.value, &is).is_ok(),
            "the term of the constant is not a snapshot of its type",
        )?;
        let runs = k.functions().runtime(&d.r#fn);
        let Some((sig, Some(_))) = runs else {
            return need(false, "no function computes the constant");
        };
        let plain = sig.type_params[..] == d.type_params[..]
            && sig.generic.is_empty()
            && sig.params.is_empty()
            && sig.needs.is_empty()
            && !sig.erased
            && sig.intrinsic.is_none()
            && matches!(&sig.ret, FnResult::Owned { ty } if *ty == d.r#type);
        need(
            plain,
            "the function that computes the constant doesn't have its type",
        )?;
        let result = mk::var(st, &sig.result);
        let promise = eq(st, image, result, d.value);
        need(
            (sig.gives.iter()).any(|g| g.1 == LogicalTy::Ty { r#type: promise }),
            "the function that computes the constant doesn't promise its value",
        )?;
    }
    Ok(())
}

/// Each value in the table is that of its constant at arguments that are
/// known, by computation in the kernel (`core.check.const.value`,
/// `Kernel.Program.constValuesOk`). The logical arguments in them are
/// variables, so the value is the same for all. A constant that this one
/// needs, itself included, is read from the table too.
pub(super) fn values_ok(k: &Kernel<'_>, st: &mut Store, library: bool) -> Chk<()> {
    let p = k.program;
    let consts = super::consts::Consts::of(p);
    let skip = checked(&p.const_values, library);
    let old = p.const_values.iter().take(skip);
    let mut seen: FxSet<String> = old.map(|v| const_key(st, &v.r#const)).collect();
    for v in p.const_values.iter().skip(skip) {
        let at = &v.r#const;
        let need = |ok: bool, why: &str| match ok {
            true => Ok(()),
            false => Err(CoreError::new(Rule::CheckConstValue, why).in_decl(&at.name)),
        };
        let Some(d) = declared(&p.constants, &at.name) else {
            return need(false, "a value of no constant");
        };
        consts.constant(st, &[], &d.r#type, at)?;
        need(
            at.args.iter().all(Ty::is_known),
            "a value at arguments that aren't known",
        )?;
        need(
            at.args.iter().all(|t| k.norm_ty(st, t) == *t),
            "a value at arguments that aren't in their normal form",
        )?;
        let mut logical = vec![];
        at.args.iter().for_each(|t| logical_args(t, &mut logical));
        let apart: FxSet<Tm> = logical.iter().copied().collect();
        need(
            apart.len() == logical.len() && logical.iter().all(|t| mk::as_var(st, *t).is_some()),
            "a value at logical arguments that aren't variables of their own",
        )?;
        need(
            seen.insert(const_key(st, at)),
            "two values of a constant at the same arguments",
        )?;
        need(
            super::values::canonical(&v.value),
            "a value that is not in the form that equal values share",
        )?;
        let value = match k.argument(st, &d.r#type, &v.value) {
            Ok(value) => value,
            Err(why) => return need(false, why),
        };
        let image = k.image(st, &d.r#type);
        let unfolded = k.const_unfolded(st, at);
        let is = eq(st, image, unfolded, value);
        let refl = mk::c(st, "Eq.refl", &[1]);
        let refl = mk::apps(st, refl, [image, value]);
        need(
            k.check(st, &[], &refl, &LogicalTy::Ty { r#type: is })
                .is_ok(),
            "the constant has another value",
        )?;
    }
    Ok(())
}
