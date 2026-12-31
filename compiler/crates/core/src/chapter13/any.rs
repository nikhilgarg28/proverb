//! Trait values (chapter 25) over the proof kernel: the parts of the
//! model's `CoreSpec.Context` and `CoreSpec.Kernel` that are about
//! `Any<|..| T>`, function for function.
//!
//! A trait value type's binders have no names. Its body writes type binder
//! `i` of the trait value type `d` levels out as the parameter
//! [`any_binder`]`(d, i)` and logical binder `j` as the variable
//! [`any_logical`]`(d, j)`. The bounds of a binder, the types of the
//! logical binders and the body all stand inside the binders.

use super::bodies::BodyRef;
use super::consts::written;
use super::kernel::{Kernel, apps, c, unit_ty};
use super::naming::Table;
use super::terms::{ShapeView, Terms, View, mk};
use super::{
    AnyBinder, Bound, Const, ConstAt, Datum, Ev, Evidence, FnResult, FnSig, Form, Len, LogicalTy,
    Mode, Program, Shape, Stmt, Tm, Ty, TyParam, ValueArg, any_binder, any_binder_depth,
    any_binder_in, any_logical, const_types,
};
use crate::proof_kernel::{Definition, Term};
use proverb_store::terms::{Store, Sym};
use std::borrow::Cow;

// ---------------------------------------------------------------------------
// Keys (`KTm.key`)

/// A name in a key, its length in bytes before it, so that a key reads in
/// one way whatever the name holds.
pub(super) fn key_name(s: &str) -> String {
    format!("{}:{s}", s.len())
}

fn keys(st: &Store, ts: &[Tm]) -> String {
    ts.iter().map(|t| format!(" {}", key(st, *t))).collect()
}

fn field_keys(st: &Store, fs: &[(String, Shape)]) -> String {
    fs.iter()
        .map(|(f, s)| format!(" {} {}", key_name(f), shape_key(st, *s)))
        .collect()
}

/// A text that two terms share exactly when they are one term. The name of
/// the permission type of a logical trait value is built from such keys
/// (`core.any.held`), as the model builds it.
pub fn key(st: &Store, t: Tm) -> String {
    let k = |t: Tm| key(st, t);
    let n = |s: Sym| key_name(st.name(s));
    // a level by what it is, not by its id in this store
    let level = |u| crate::proof_kernel::Level::read(st, u);
    match st.tm_view(t) {
        View::Var { x } => format!("(var {})", n(x)),
        View::Bound { i } => format!("(bound {i})"),
        View::Local { .. } => unreachable!("a program's terms name their variables"),
        View::Sort { u } => format!("(sort {})", level(u)),
        View::Const { name, levels } => {
            let ls: String = st
                .items(levels)
                .iter()
                .map(|&l| format!(" {}", level(l)))
                .collect();
            format!("(const {}{ls})", n(name))
        }
        View::App { f, args } => {
            (st.args_items(args).into_iter()).fold(k(f), |f, a| format!("(app {f} {})", k(a)))
        }
        View::Lam { domain, body } => format!("(lam {} {})", k(domain), k(body)),
        View::Pi { domain, body } => format!("(pi {} {})", k(domain), k(body)),
        View::LetE { ty, value, body } => {
            format!("(let {} {} {})", k(ty), k(value), k(body))
        }
        View::Nat { n } => format!("(nat {})", st.digits(n)),
        View::Field { t, f } => format!("(field {} {})", k(t), n(f)),
        View::SetField { t, f, v } => format!("(set {} {} {})", k(t), n(f), k(v)),
        View::Record { s, values } => {
            format!(
                "(record {}{})",
                shape_key(st, s),
                keys(st, &st.tms_items(values))
            )
        }
        View::IsBool { t, value } => format!("(is {} {value})", k(t)),
        View::Variant { s, v, values } => format!(
            "(variant {} {}{})",
            shape_key(st, s),
            n(v),
            keys(st, &st.tms_items(values))
        ),
        View::ShapeTy { s } => format!("(shape {})", shape_key(st, s)),
        View::Cases { s, t, r, u, arms } => format!(
            "(cases {} {} {} {}{})",
            shape_key(st, s),
            k(t),
            k(r),
            level(u),
            keys(st, &st.tms_items(arms))
        ),
        View::Model { t, r } => format!("(model {} {})", k(t), k(r)),
        View::Unrepresented { what } => format!("(unrepresented {})", n(what)),
        View::Hole { id } => format!("(hole {id})"),
        View::Now { id, x } => format!("(now {id} {})", n(x)),
    }
}

fn shape_key(st: &Store, s: Shape) -> String {
    match st.shape_view(s) {
        ShapeView::Scalar { r#type } => format!("(scalar {})", key(st, r#type)),
        ShapeView::Proof { prop } => format!("(proof {})", key(st, prop)),
        ShapeView::Record { name, fields } => format!(
            "(record {}{})",
            key_name(st.name(name)),
            field_keys(st, &mk::parts_named(st, fields))
        ),
        ShapeView::Named { name, args } => format!(
            "(named {}{})",
            key_name(st.name(name)),
            keys(st, &st.tms_items(args))
        ),
    }
}

impl LogicalTy {
    pub fn key(&self, st: &Store) -> String {
        match self {
            LogicalTy::Ty { r#type } => format!("(ty {})", key(st, *r#type)),
            LogicalTy::Snap { s } => format!("(snap {})", shape_key(st, *s)),
            LogicalTy::None => "(none)".into(),
            LogicalTy::Defined { r#type, value } => {
                format!("(defined {} {})", r#type.key(st), key(st, *value))
            }
        }
    }
}

/// A text that two values share only when they are one value
/// (`core.check.const.arg`, `Kernel.datumKey`).
pub fn datum_key(d: &Datum) -> String {
    let keys =
        |xs: &[Datum]| -> String { xs.iter().map(|x| format!(" {}", datum_key(x))).collect() };
    match d {
        Datum::Const { c } => match c {
            Const::Int {
                value,
                width,
                signed,
                size,
            } => format!("(int {value} {width} {signed} {size})"),
            Const::Bool { value } => value.to_string(),
            Const::Char { scalar } => format!("(char {scalar})"),
            Const::Unit => "unit".into(),
            Const::Str { value } => format!("(str {})", key_name(value)),
        },
        Datum::Fields { xs } => format!("(fields{})", keys(xs)),
        Datum::Variant { v, xs } => format!("(variant {}{})", key_name(v), keys(xs)),
        Datum::Array { xs } => format!("(array{})", keys(xs)),
        Datum::Repeated { x } => format!("(repeated {})", datum_key(x)),
        Datum::Address { x } => format!("(address {})", key_name(x)),
        Datum::Within { m, x } => format!("(within {} {})", key_name(m), datum_key(x)),
        Datum::Handle { x } => format!("(handle {})", datum_key(x)),
        Datum::Slice { n, x } => format!("(slice {n} {})", datum_key(x)),
    }
}

/// A text that two types share only when they are one type, up to the
/// evidence in them, which their arguments fix (`Kernel.tyKey`).
pub fn ty_key(st: &Store, t: &Ty) -> String {
    key_of(st, t, false)
}

/// [`ty_key`] with nothing said about the logical arguments but how many
/// there are, for what doesn't depend on them (`Kernel.constKey`).
pub(super) fn bare_key(st: &Store, t: &Ty) -> String {
    key_of(st, t, true)
}

fn key_of(st: &Store, t: &Ty, bare: bool) -> String {
    let k = |t: &Ty| key_of(st, t, bare);
    let terms = |ts: &[Tm]| {
        if bare {
            " _".repeat(ts.len())
        } else {
            keys(st, ts)
        }
    };
    let types = |ts: &[Ty]| -> String { ts.iter().map(|t| format!(" {}", k(t))).collect() };
    let constant = |k: &ConstAt| {
        format!(
            "(constant {} {}{})",
            key_name(&k.name),
            k.args.len(),
            types(&k.args)
        )
    };
    let len = |n: &Len| match n {
        Len::Lit { n } => n.to_string(),
        Len::Param { name } => format!("(length {})", key_name(name)),
        Len::Named { at } => constant(at),
    };
    match t {
        Ty::Int {
            width,
            signed,
            size,
        } => format!("(int {width} {signed} {size})"),
        Ty::Bool => "bool".into(),
        Ty::Char => "char".into(),
        Ty::Float { width } => format!("(float {width})"),
        Ty::Str => "str".into(),
        Ty::Never => "never".into(),
        Ty::Ptr { target } => format!("(ptr {})", k(target)),
        Ty::Static { target } => format!("(static {})", k(target)),
        Ty::Slice { elem } => format!("(slice {})", k(elem)),
        Ty::Array { elem, len: n } => format!("(array {} {})", k(elem), len(n)),
        Ty::Const { arg } => format!("(const {})", len(arg)),
        Ty::Value { r#type, arg } => match &**arg {
            ValueArg::Data { d } => format!("(value {} {})", k(r#type), datum_key(d)),
            ValueArg::Param { name } => {
                format!("(value {} (param {}))", k(r#type), key_name(name))
            }
            ValueArg::Named { at } => format!("(value {} {})", k(r#type), constant(at)),
        },
        Ty::Param { name } => format!("(param {})", key_name(name)),
        Ty::Logical {
            ty,
            form: Form::Plain,
        } => format!("(logical {})", ty.key(st)),
        Ty::Logical { ty, form } => format!("(logical {} {})", ty.key(st), form_key(st, form)),
        Ty::Tuple { elems, proofs } => format!("(tuple {proofs:?}{})", types(elems)),
        Ty::Named {
            name,
            args,
            indices,
            ..
        } => format!(
            "(named {} {}{}{})",
            key_name(name),
            args.len(),
            types(args),
            terms(indices)
        ),
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
            ..
        } => format!(
            "(assoc {} {} {}{}{})",
            key_name(r#trait),
            key_name(name),
            args.len(),
            types(args),
            terms(indices)
        ),
        Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => {
            let modes: Vec<&str> = (modes.iter())
                .map(|m| match m {
                    Mode::Val => "val",
                    Mode::Shr => "shr",
                    Mode::Mut => "mut",
                })
                .collect();
            let head = match t {
                Ty::ExternFn { .. } => "extern",
                _ => "fn",
            };
            format!(
                "({head} [{}]{} {})",
                modes.join(", "),
                types(params),
                k(ret)
            )
        }

        Ty::Any {
            binders,
            logicals,
            body,
        } => {
            let bound = |b: &super::AnyBound| {
                let fixed: String =
                    b.2.iter()
                        .map(|(n, t)| format!(" (= {} {})", key_name(n), k(t)))
                        .collect();
                format!(" ({}{}{fixed})", key_name(&b.0), types(&b.1))
            };
            let binders: String = (binders.iter())
                .map(|(bounds, marks)| {
                    let bounds: String = bounds.iter().map(bound).collect();
                    format!(" ({} {}{bounds})", marks.maybe_linear, marks.maybe_local)
                })
                .collect();
            let logicals: String = logicals.iter().map(|a| format!(" {}", a.key(st))).collect();
            format!("(any{binders}{logicals} {})", k(body))
        }
    }
}

/// [`ty_key`] for a form (`Kernel.formKey`).
fn form_key(st: &Store, f: &Form) -> String {
    match f {
        Form::Plain => "plain".into(),
        Form::Snap { ty } => format!("(snap {})", ty_key(st, ty)),
        Form::Model { ty } => format!("(model {})", ty_key(st, ty)),
        Form::Itself { ty } => format!("(self {})", ty_key(st, ty)),
        Form::Parts { forms } => {
            let forms: String = forms
                .iter()
                .map(|f| format!(" {}", form_key(st, f)))
                .collect();
            format!("(parts{forms})")
        }
    }
}

/// What stands for something of `t` that no term is known for
/// (`Kernel.unknownOf`). It says which type, since a term that nothing is
/// known of may still be compared as it is written: two such types never
/// pass for one another.
pub(super) fn unknown_of(st: &mut Store, what: &str, t: &Ty) -> Tm {
    let what = format!("{what} of {}", ty_key(st, t));
    mk::unrepresented(st, &what)
}

// ---------------------------------------------------------------------------
// Types (`CTy.instAny`, `CTy.mentions`)

/// What replaces a trait value type's logical binders in a term and in a
/// logical type, by the level of the trait value type they are read at.
pub struct AnyInst<'a> {
    pub tm: &'a dyn Fn(&mut Store, usize, &Tm) -> Tm,
    pub lt: &'a dyn Fn(&mut Store, usize, &LogicalTy) -> LogicalTy,
}

// The receiver of a bound inside the payload must be renamed along
// with the field's type, or it still names the unopened binder.
fn inst_evidence(st: &mut Store, d: usize, tys: &[Ty], inst: &AnyInst<'_>, es: &[Ev]) -> Vec<Ev> {
    es.iter()
        .map(|e| match e {
            Ev::Bound { recv, k, via } => Ev::Bound {
                recv: recv.inst_any(st, d, tys, inst),
                k: *k,
                via: via.clone(),
            },
            Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => Ev::Impl {
                name: *name,
                types: types.iter().map(|t| t.inst_any(st, d, tys, inst)).collect(),
                indices: indices.iter().map(|t| (inst.tm)(st, d, t)).collect(),
                reqs: inst_evidence(st, d, tys, inst, reqs).into(),
            },
        })
        .collect()
}

impl Ty {
    /// A trait value type's body with the binders of the trait value type
    /// `d` levels out replaced (`core.any.type`): type binder `i` by
    /// `tys[i]`, and the logical binders by what `inst` does to a term and
    /// a logical type there. Entering a nested trait value type adds one
    /// level. This both opens a trait value (`core.any.open`, with the
    /// opened names) and types a construction (`core.any.construct`, with
    /// the witnesses).
    pub fn inst_any(&self, st: &mut Store, d: usize, tys: &[Ty], inst: &AnyInst<'_>) -> Ty {
        let one = |st: &mut Store, t: &Ty| Box::new(t.inst_any(st, d, tys, inst));
        let all = |st: &mut Store, ts: &[Ty]| {
            ts.iter()
                .map(|t| t.inst_any(st, d, tys, inst))
                .collect::<Vec<_>>()
        };
        let tms =
            |st: &mut Store, ts: &[Tm]| ts.iter().map(|t| (inst.tm)(st, d, t)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(st, target),
            },
            Ty::Static { target } => Ty::Static {
                target: one(st, target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(st, elem),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: one(st, elem),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(st, elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(st, args).into(),
                indices: tms(st, indices).into(),
                evidence: Evidence(inst_evidence(st, d, tys, inst, &evidence.0).into()),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: one(st, ret),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: one(st, ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => Ty::Assoc {
                r#trait: *r#trait,
                name: *name,
                args: all(st, args).into(),
                indices: tms(st, indices).into(),
                evidence: Evidence(inst_evidence(st, d, tys, inst, &evidence.0).into()),
            },
            Ty::Param { name } => (0..tys.len())
                .find(|i| any_binder(d, *i) == *name)
                .map_or_else(|| self.clone(), |i| tys[i].clone()),
            Ty::Logical { ty, form } => Ty::Logical {
                ty: (inst.lt)(st, d, ty),
                form: form.map(&mut |t| t.inst_any(st, d, tys, inst)),
            },
            // a nested trait value type's bounds stand inside its own
            // binders, as its logical binders' types and its body do
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|(bounds, m)| {
                        let bounds = bounds
                            .iter()
                            .map(|b| b.map(|t| t.inst_any(st, d + 1, tys, inst)))
                            .collect();
                        (bounds, *m)
                    })
                    .collect(),
                logicals: logicals.iter().map(|a| (inst.lt)(st, d + 1, a)).collect(),
                body: Box::new(body.inst_any(st, d + 1, tys, inst)),
            },
            _ => self.clone(),
        }
    }

    /// The type parameter, const parameter or opened name `a` occurs in the
    /// type, or the logical variable `a` occurs in a term or logical type in it
    /// (`core.any.witness`, `core.any.exit`).
    pub fn mentions(&self, st: &Store, a: &str) -> bool {
        self.any_name(st, &|x| x == a)
    }

    /// The type has an associated type in it, at any depth.
    pub fn names_assoc(&self) -> bool {
        super::founded::names_assoc(self)
    }

    /// Some type or const parameter of the type, or variable of a term or logical
    /// type in it, satisfies `p`.
    pub fn any_name(&self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        self.any_part(p, &|t| t.any_var(st, p), &|a| a.any_var(st, p))
    }

    /// Some variable of a term or logical type in the type satisfies `p`.
    pub fn any_term_var(&self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        self.any_part(&|_| false, &|t| t.any_var(st, p), &|a| a.any_var(st, p))
    }

    /// The type mentions an earlier element of a tuple type that it stands in,
    /// or is a tuple type with an element that does.
    pub(super) fn names_element(&self, st: &Store) -> bool {
        let open = |id| st.info(id).loose() > 0;
        self.any_part(&|_| false, &|t| open(t.0), &|a| match a {
            LogicalTy::Ty { r#type } | LogicalTy::Defined { value: r#type, .. } => open(r#type.0),
            LogicalTy::Snap { s } => open(s.0),
            LogicalTy::None => false,
        })
    }

    /// Some type or const parameter of the type satisfies `name`, or some term
    /// in it `term`, or a type of the logic `logical` (`CTy.mentions`).
    fn any_part(
        &self,
        name: &dyn Fn(&str) -> bool,
        term: &dyn Fn(&Tm) -> bool,
        logical: &dyn Fn(&LogicalTy) -> bool,
    ) -> bool {
        let one = |t: &Ty| t.any_part(name, term, logical);
        let all = |ts: &[Ty]| ts.iter().any(one);
        match self {
            Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => one(t),
            Ty::Array { elem, len } => len.param().is_some_and(name) || one(elem),
            Ty::Const { arg } => arg.param().is_some_and(name),
            Ty::Value { arg, .. } => arg.param().is_some_and(name),
            Ty::Tuple { elems, .. } => all(elems),
            Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
                all(args) || indices.iter().any(term)
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                all(params) || one(ret)
            }
            Ty::Param { name: a } => name(a),
            Ty::Logical { ty, form } => logical(ty) || form.any(&mut |t| one(t)),
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                binders
                    .iter()
                    .any(|b| b.0.iter().any(|e| e.types().any(one)))
                    || logicals.iter().any(logical)
                    || one(body)
            }
            _ => false,
        }
    }
}

/// The same inline-parameter relation used by Core admission, cached
/// once per program for consumers that need a fixed runtime layout.
pub struct InlineParameters(super::founded::Held);

impl InlineParameters {
    pub fn new(p: &Program) -> Self {
        Self(super::founded::held_params(p))
    }

    pub fn fixed(&self, ty: &Ty) -> bool {
        super::founded::inline_params(&self.0, ty).is_empty()
    }
}

/// A trait value type's body at the witnesses given (`core.any.construct`):
/// type binder `i` replaced by `cs[i]`, logical binder `j` by `ts[j]`, at
/// every level of nesting (`anyAt`).
pub fn any_at(st: &mut Store, cs: &[Ty], ts: &[Tm], body: &Ty) -> Ty {
    let terms = |d: usize| -> Vec<(String, Tm)> {
        ts.iter()
            .enumerate()
            .map(|(j, t)| (any_logical(d, j), *t))
            .collect()
    };
    body.inst_any(
        st,
        0,
        cs,
        &AnyInst {
            tm: &|st, d, t| t.subst(st, &terms(d)),
            lt: &|st, d, a| a.subst(st, &terms(d)),
        },
    )
}

/// The bounds of a binder at the witnesses given (`boundsAt`).
pub fn bounds_at(st: &mut Store, cs: &[Ty], ts: &[Tm], bs: &[super::AnyBound]) -> Vec<Bound> {
    bs.iter()
        .map(|b| b.map(|t| any_at(st, cs, ts, t)).bound())
        .collect()
}

/// The scope inside the body of a trait value type with these binders
/// (`Program.inAny`): each binder a type parameter so bounded
/// (`gen.any.class`), the names of enclosing binders one level further
/// out.
pub fn in_any(scope: &[TyParam], bs: &[AnyBinder]) -> Vec<TyParam> {
    scope
        .iter()
        .map(|p| TyParam {
            name: any_binder_in(&p.name).into(),
            ..p.clone()
        })
        .chain(bs.iter().enumerate().map(|(i, (bounds, marks))| TyParam {
            name: any_binder(0, i).into(),
            r#const: false,
            ty: None,
            bounds: bounds.iter().cloned().map(super::AnyBound::bound).collect(),
            maybe_linear: marks.maybe_linear,
            maybe_local: marks.maybe_local,
            copy: false,
            phantom: false,
            any_level: false,
            maybe_foreign: false,
        }))
        .collect()
}

// ---------------------------------------------------------------------------
// The kernel type of a trait value type (`core.any.kernel`)

/// The type mentions a type binder of one of the `k` trait value types it
/// stands in (`lvl` more were entered inside it).
fn mentions_any_binder(k: usize, lvl: usize, t: &Ty) -> bool {
    let all = |ts: &[Ty], lvl: usize| ts.iter().any(|t| mentions_any_binder(k, lvl, t));
    match t {
        Ty::Param { name } => any_binder_depth(name).is_some_and(|d| d >= lvl && d < lvl + k),
        Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
            mentions_any_binder(k, lvl, t)
        }
        Ty::Array { elem, .. } => mentions_any_binder(k, lvl, elem) || all(const_types(t), lvl),
        Ty::Const { .. } | Ty::Value { .. } => all(const_types(t), lvl),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            all(ts, lvl)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            all(params, lvl) || mentions_any_binder(k, lvl, ret)
        }
        Ty::Any { binders, body, .. } => {
            binders.iter().any(|b| {
                b.0.iter()
                    .any(|e| e.types().any(|t| mentions_any_binder(k, lvl + 1, t)))
            }) || mentions_any_binder(k, lvl + 1, body)
        }
        _ => false,
    }
}

/// The skeleton of a part of a trait value type, `k` trait value types in:
/// every largest part that mentions no binder is a hole, collected in
/// order; the rest is written out. None where a part that mentions a
/// binder has a form not given a kernel type yet: a logical binder, an
/// index term, a logical type, or a const parameter.
fn any_skeleton_at(st: Option<&Store>, k: usize, t: &Ty, holes: &mut Vec<Ty>) -> Option<String> {
    // a const argument is no type to abstract
    if let Ty::Const { arg } = t {
        return match arg {
            Len::Lit { n } => Some(n.to_string()),
            Len::Param { .. } | Len::Named { .. } => None,
        };
    }
    if let Ty::Value { arg, .. } = t {
        return match &**arg {
            ValueArg::Data { .. } => st.map(|st| ty_key(st, t)),
            ValueArg::Param { .. } | ValueArg::Named { .. } => None,
        };
    }
    if !mentions_any_binder(k, 0, t) {
        holes.push(t.clone());
        return Some(format!("_{}", holes.len() - 1));
    }
    let list = |ts: &[Ty], holes: &mut Vec<Ty>| -> Option<String> {
        Some(
            ts.iter()
                .map(|t| any_skeleton_at(st, k, t, holes))
                .collect::<Option<Vec<_>>>()?
                .join(", "),
        )
    };
    match t {
        Ty::Param { name } => Some(name.to_string()),
        Ty::Ptr { target } => Some(format!("Ptr<{}>", any_skeleton_at(st, k, target, holes)?)),
        Ty::Static { target } => Some(format!(
            "#static<{}>",
            any_skeleton_at(st, k, target, holes)?
        )),
        Ty::Slice { elem } => Some(format!("[{}]", any_skeleton_at(st, k, elem, holes)?)),
        Ty::Array {
            elem,
            len: Len::Lit { n },
        } => Some(format!("[{}; {n}]", any_skeleton_at(st, k, elem, holes)?)),
        Ty::Tuple { elems, .. } => Some(format!("({})", list(elems, holes)?)),
        Ty::Named {
            name,
            args,
            indices,
            ..
        } if indices.is_empty() => Some(format!("{name}<{}>", list(args, holes)?)),
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
            ..
        } if indices.is_empty() => Some(format!("{trait}::{name}<{}>", list(args, holes)?)),
        Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => {
            let ps = params
                .iter()
                .map(|t| any_skeleton_at(st, k, t, holes))
                .collect::<Option<Vec<_>>>()?;
            // the model pairs the modes with the parameters
            let ps: Vec<String> = modes
                .iter()
                .zip(ps)
                .map(|(m, p)| {
                    let m = match m {
                        Mode::Val => "",
                        Mode::Shr => "&",
                        Mode::Mut => "&mut ",
                    };
                    format!("{m}{p}")
                })
                .collect();
            let r = any_skeleton_at(st, k, ret, holes)?;
            let c = if matches!(t, Ty::ExternFn { .. }) {
                "extern "
            } else {
                ""
            };
            Some(format!("{c}fn({}) -> {r}", ps.join(", ")))
        }
        Ty::Any {
            binders,
            logicals,
            body,
        } if logicals.is_empty() => any_skeleton_any(st, k, binders, body, holes),
        _ => None,
    }
}

/// A binder's bounds as a skeleton reads them, the bounds' arguments `k`
/// trait value types in.
fn binder_key(st: Option<&Store>, k: usize, b: &AnyBinder, holes: &mut Vec<Ty>) -> Option<String> {
    let bounds =
        b.0.iter()
            .map(|super::AnyBound(i, args, bindings)| {
                let mut args = args
                    .iter()
                    .map(|t| any_skeleton_at(st, k, t, holes))
                    .collect::<Option<Vec<_>>>()?;
                for (n, t) in bindings {
                    args.push(format!("{n} = {}", any_skeleton_at(st, k, t, holes)?));
                }
                Some(format!("{i}<{}>", args.join(", ")))
            })
            .collect::<Option<Vec<_>>>()?;
    let discard = if b.1.maybe_linear { "?Discard + " } else { "" };
    let send = if b.1.maybe_local { "?Send + " } else { "" };
    Some(format!("{discard}{send}{}", bounds.join(" + ")))
}

fn any_skeleton_any(
    st: Option<&Store>,
    k: usize,
    bs: &[AnyBinder],
    body: &Ty,
    holes: &mut Vec<Ty>,
) -> Option<String> {
    let binders = bs
        .iter()
        .map(|b| binder_key(st, k + 1, b, holes))
        .collect::<Option<Vec<_>>>()?;
    let body = any_skeleton_at(st, k + 1, body, holes)?;
    Some(format!("Any<|{}| {body}>", binders.join(", ")))
}

/// The skeleton of a trait value type and the parts it abstracts, in order
/// (`core.any.kernel`).
pub fn any_skeleton(st: &Store, t: &Ty) -> Option<(String, Vec<Ty>)> {
    skeleton(Some(st), t)
}

/// [`any_skeleton`] where no store is at hand; none where it would name the
/// value of a const argument.
pub fn any_skeleton_without_values(t: &Ty) -> Option<(String, Vec<Ty>)> {
    skeleton(None, t)
}

fn skeleton(st: Option<&Store>, t: &Ty) -> Option<(String, Vec<Ty>)> {
    match t {
        Ty::Any {
            binders,
            logicals,
            body,
        } if logicals.is_empty() => {
            let mut holes = vec![];
            let s = any_skeleton_any(st, 0, binders, body, &mut holes)?;
            Some((s, holes))
        }
        _ => None,
    }
}

/// The name of the kernel's constant for a skeleton.
pub fn any_const(skeleton: &str) -> String {
    format!("Any#{skeleton}")
}

/// The kernel's opaque type for a skeleton that abstracts `n` types
/// (`core.any.kernel`): a definition whose body the kernel does not unfold,
/// so nothing is known of its values but equality. It is a definition, not
/// an axiom: its body is `PUnit`.
fn any_definition(skeleton: &str, n: usize) -> Definition {
    let mut r#type = Term::Sort { level: 1.into() };
    let mut value = Term::Constant {
        name: "PUnit".into(),
        levels: vec![1.into()],
    };
    for i in (0..n).rev() {
        let sort = || {
            Box::new(Term::Sort {
                level: crate::proof_kernel::Level::param(i as u32),
            })
        };
        r#type = Term::Pi {
            domain: sort(),
            body: Box::new(r#type),
        };
        value = Term::Lam {
            domain: sort(),
            body: Box::new(value),
        };
    }
    Definition {
        level_params: n as u32,
        name: any_const(skeleton),
        r#type: r#type.into(),
        value: value.into(),
        opaque_body: true,
    }
}

impl Kernel<'_> {
    /// The snapshot type of a trait value type (`shapeOfTy`): a logical
    /// trait value is seen as a permission is (`core.any.held`); a run-time
    /// one has the opaque constant of its skeleton, applied to the snapshot
    /// types of the parts it abstracts (`core.any.kernel`).
    pub(super) fn any_shape(
        &self,
        st: &mut Store,
        t: &Ty,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
    ) -> Option<Shape> {
        if t.is_logical() {
            let u = unit_ty(st);
            return Some(mk::scalar(st, u));
        }
        let t = self.norm_ty(st, t);
        let (skeleton, holes) = any_skeleton(st, &t)?;
        let args: Vec<Tm> = holes.iter().map(|h| image(st, h)).collect();
        let mut levels = vec![];
        {
            for a in &args {
                levels.push(self.sort_of(st, &[], a)?);
            }
        }
        let f = c(st, &any_const(&skeleton), &levels);
        let ty = apps(st, f, args);
        Some(mk::scalar(st, ty))
    }

    /// The logical variable occurs in the logical type, or in the term
    /// (`core.any.witness`, `core.any.exit`).
    pub fn occurs(&self, st: &Store, x: &str, a: &LogicalTy) -> bool {
        a.any_var(st, &|y| y == x)
    }

    pub fn occurs_tm(&self, st: &Store, x: &str, t: &Tm) -> bool {
        t.any_var(st, &|y| y == x)
    }

    /// `core.any.type`: each binder of the trait value type names a
    /// declared trait at most once, its bounds in the order of the traits'
    /// declarations, and a run-time body holds none of the type binders
    /// inline, so its layout does not depend on the witnesses
    /// (`gen.any.layout`, by the relation of `types.decl.finite`).
    pub fn any_type(&self, t: &Ty) -> bool {
        let Ty::Any { binders, body, .. } = t else {
            return false;
        };
        let index = |i: &str| self.program.traits.iter().position(|t| t.name == i);
        let ordered = binders.iter().all(|(bounds, _)| {
            let Some(is) = bounds
                .iter()
                .map(|b| {
                    let i = index(&b.0)?;
                    let mut names = self.program.traits[i].assocs.iter();
                    for (n, _) in &b.2 {
                        names.find(|m| *m == n)?;
                    }
                    Some(i)
                })
                .collect::<Option<Vec<_>>>()
            else {
                return false;
            };
            // strictly increasing: in order, and no trait twice
            is.windows(2).all(|w| w[0] < w[1])
        });
        let layout = match **body {
            Ty::Logical { .. } => true,
            _ => {
                let own: Vec<String> = (0..binders.len()).map(|i| any_binder(0, i)).collect();
                !super::founded::inline_params(self.held_params(), body)
                    .iter()
                    .any(|x| own.contains(x))
            }
        };
        ordered && layout
    }
}

// ---------------------------------------------------------------------------
// The kernel's constants for the trait value types of a program

/// Trait values, tuples with proof positions and arguments that are values
/// but no scalars in written types, including nested ones
/// (`admissionNodes`, `valuesIn`).
fn admission_nodes<'t>(t: &'t Ty, out: &mut Vec<&'t Ty>) {
    const_types(t).iter().for_each(|t| admission_nodes(t, out));
    match t {
        Ty::Value { r#type, arg } => {
            admission_nodes(r#type, out);
            if let ValueArg::Data { d } = &**arg
                && !matches!(d, Datum::Const { .. })
            {
                out.push(t);
            }
        }
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => admission_nodes(t, out),
        Ty::Tuple { elems, proofs } => {
            if !proofs.is_empty() {
                out.push(t);
            }
            elems.iter().for_each(|t| admission_nodes(t, out));
        }
        Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| admission_nodes(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            params.iter().for_each(|t| admission_nodes(t, out));
            admission_nodes(ret, out)
        }
        Ty::Any { binders, body, .. } => {
            out.push(t);
            for b in binders {
                for e in &b.0 {
                    e.types().for_each(|t| admission_nodes(t, out));
                }
            }
            admission_nodes(body, out)
        }
        _ => {}
    }
}

// Visit in model order and retain only types with work for admission.
// In particular, a body with many ordinary locals needs no temporary list.
pub(super) fn collect<'t>(types: impl IntoIterator<Item = &'t Ty>, out: &mut Vec<&'t Ty>) {
    for ty in types {
        admission_nodes(ty, out);
    }
}

/// The types of [`collect`] that a body writes.
pub(super) fn stmt_tys<'t>(body: &'t Stmt, out: &mut Vec<&'t Ty>) {
    written(body, &mut |w| {
        if let Some(t) = w.ty() {
            admission_nodes(t, out);
        }
    });
}

impl super::Bound {
    /// The types the bound mentions (`Bound.tys`).
    pub(super) fn types(&self) -> impl Iterator<Item = &Ty> {
        self.args.iter().chain(self.bindings.iter().map(|b| &b.1))
    }
}

impl FnSig {
    /// The types a call replaces the generic parameters in: those of the
    /// parameters' bounds, then [`Self::signature_types`].
    pub fn types(&self) -> impl Iterator<Item = &Ty> {
        self.type_params
            .iter()
            .flat_map(|q| &q.bounds)
            .flat_map(super::Bound::types)
            .chain(self.signature_types())
    }

    /// Parameter types followed by the owned result or each place result.
    pub fn signature_types(&self) -> impl Iterator<Item = &Ty> {
        let (owned, places): (_, &[(bool, Ty)]) = match &self.ret {
            FnResult::Owned { ty } => (Some(ty), &[]),
            FnResult::Places { components } => (None, components),
        };
        self.params
            .iter()
            .map(|q| &q.1.1)
            .chain(owned)
            .chain(places.iter().map(|c| &c.1))
    }
}

/// Positions in an exact library prefix, never normalized types or
/// judgments. Keep statements with any work for admission, including
/// malformed tuples. Their interpretation can depend on the client.
#[derive(Default)]
pub(super) struct BodyTypes {
    ordinary: Vec<usize>,
    ordinary_len: usize,
    inline: Vec<usize>,
    inline_len: usize,
}

impl BodyTypes {
    pub(super) fn index(p: &Program) -> Self {
        let contributes = |body: &Stmt| {
            let mut nodes = Vec::new();
            stmt_tys(body, &mut nodes);
            !nodes.is_empty()
        };
        Self {
            ordinary: p.bodies.admission().map(|(i, _)| i).collect(),
            ordinary_len: p.bodies.len(),
            inline: p
                .erased_fns
                .iter()
                .enumerate()
                .filter_map(|(i, (_, (_, body)))| contributes(body.as_ref()?).then_some(i))
                .collect(),
            inline_len: p.erased_fns.len(),
        }
    }

    // Body order is significant for generated constants. All ordinary
    // bodies, including the client's, precede the first inline body.
    fn bodies<'a>(&'a self, p: &'a Program) -> impl Iterator<Item = BodyRef<'a>> {
        let ordinary = self.ordinary.iter().map(|&i| p.bodies.row(i));
        let clients = p.bodies.iter_after(self.ordinary_len);
        let clients = clients.filter(|row| !row.inert());
        let inline = self.inline.iter().map(|&i| &p.erased_fns[i]);
        let inline = inline.chain(p.erased_fns.iter().skip(self.inline_len));
        let inline = inline.filter_map(|(_, (_, body))| body.as_ref());
        (ordinary.chain(clients).map(BodyRef::Row)).chain(inline.map(BodyRef::Erased))
    }
}

/// Whether a tuple's proof positions are increasing indices of logical
/// terms. Another type has none.
fn proof_positions_ok(t: &Ty) -> bool {
    let Ty::Tuple { elems, proofs } = t else {
        return true;
    };
    let term = |i: &usize| {
        let elem = elems.get(*i);
        matches!(
            elem,
            Some(Ty::Logical {
                ty: LogicalTy::Ty { .. },
                ..
            })
        )
    };
    proofs.windows(2).all(|w| w[0] < w[1]) && proofs.iter().all(term)
}

/// The types that a row writes that is no function's.
pub(super) fn row_types<'t>(p: &'t Program, table: Table, i: usize, out: &mut Vec<&'t Ty>) {
    match table {
        Table::Struct => out.extend(p.structs[i].fields.iter().map(|f| &f.1)),
        Table::Enum => out.extend(p.enums[i].variants.iter().flat_map(|v| &v.1)),
        Table::Trait => {
            let members = p.traits[i].members.iter();
            members.for_each(|m| out.extend(m.1.signature_types()))
        }
        Table::Impl => out.push(&p.impls[i].ty),
        Table::Static => out.extend(p.statics.get(i).map(|d| &d.ty)),
        _ => {}
    }
}

/// What [`prepare_types`] reads of the types of [`row_types`], and the values
/// of those beside them.
pub(super) fn row_tys<'t>(p: &'t Program, table: Table, i: usize, out: &mut Vec<&'t Ty>) {
    let mut types = vec![];
    row_types(p, table, i, &mut types);
    collect(types, out);
    super::values::beside(p, table, i, &mut |t| value_nodes(t, out));
}

/// The values among [`admission_nodes`].
pub(super) fn value_nodes<'t>(t: &'t Ty, out: &mut Vec<&'t Ty>) {
    let mut nodes = vec![];
    admission_nodes(t, &mut nodes);
    out.extend(nodes.into_iter().filter(|t| matches!(t, Ty::Value { .. })));
}

/// The values of the types that a signature writes in its bounds.
pub(super) fn bound_values<'t>(sig: &'t FnSig, out: &mut Vec<&'t Ty>) {
    let bounds = sig.type_params.iter().flat_map(|q| &q.bounds);
    bounds
        .flat_map(|b| b.types())
        .for_each(|t| value_nodes(t, out));
}

/// The values among `nodes`, with their types.
fn value_args(nodes: &[impl std::borrow::Borrow<Ty>]) -> Vec<(Ty, Datum)> {
    let value = |t: &Ty| match t {
        Ty::Value { r#type, arg } => match &**arg {
            ValueArg::Data { d } => Some(((**r#type).clone(), d.clone())),
            ValueArg::Param { .. } | ValueArg::Named { .. } => None,
        },
        _ => None,
    };
    nodes.iter().filter_map(|t| value(t.borrow())).collect()
}

/// Whether [`prepare_types`] would accept these types, with `k`'s program
/// as it is: it has the constant of every trait value type among them.
pub(super) fn prepared(k: &Kernel<'_>, st: &mut Store, nodes: &[&Ty]) -> bool {
    let definitions = &k.program.definitions;
    let has = |d: &Definition| {
        let at = definitions.position(&d.name);
        at.and_then(|i| definitions.get(i)) == Some(d)
    };
    let values = value_args(nodes);
    if !super::values::definitions(st, k.program, &values)
        .iter()
        .all(has)
    {
        return false;
    }
    nodes.iter().all(|t| {
        let mut known = || {
            let t = k.norm_ty(st, t);
            let skeleton = any_skeleton(st, &t);
            skeleton.is_none_or(|(skeleton, _)| {
                let name = any_const(&skeleton);
                k.program.definitions.0.iter().any(|d| d.name == name)
            })
        };
        proof_positions_ok(t) && (!matches!(t, Ty::Any { .. }) || known())
    })
}

/// The kernel's constant for the key of each `static mut` of `p`.
pub fn static_keys(p: &Program) -> Vec<Definition> {
    (p.statics.iter().filter(|d| d.mutable).enumerate())
        .map(|(i, d)| super::kernel::static_key_definition(&d.name, i))
        .collect()
}

/// Whether [`prepare_types`] would add no key of a static to `p`, and refuse
/// none that it has.
pub(super) fn keyed(p: &Program) -> bool {
    let definitions = &p.definitions;
    let named = |key: &Definition| definitions.get(definitions.position(&key.name)?);
    static_keys(p).iter().all(|key| named(key) == Some(key))
}

/// The program with the kernel's constant for each trait value type it
/// writes (`core.any.kernel`), one per skeleton, and for the key of each
/// `static mut`, and with `values` for each value that a type has as an
/// argument (`Program.prepareTypes`). A skeleton does not change under
/// substitution, so the types a program writes give every constant its
/// checking needs. A program that has neither is itself.
pub(super) fn prepare_types<'p>(
    functions: &super::functions::Functions,
    st: &mut Store,
    p: &'p Program,
    library: Option<&BodyTypes>,
    threads: usize,
    values: bool,
) -> super::check::Chk<Cow<'p, Program>> {
    // A constant of the table is its value wherever a type names it.
    let known = p.const_values.iter().filter_map(|v| {
        let d = p.constants.iter().find(|d| d.name == v.r#const.name)?;
        let r#type = Box::new(d.r#type.clone());
        let d = v.value.clone();
        let arg = ValueArg::Data { d }.into();
        Some(Ty::Value { r#type, arg })
    });
    let known: Vec<_> = known.collect();
    let mut nodes = vec![];
    known.iter().for_each(|t| value_nodes(t, &mut nodes));
    for (_, sig) in functions.admission_signatures() {
        collect(sig.signature_types(), &mut nodes);
        bound_values(sig, &mut nodes);
    }
    for (table, len) in [
        (Table::Struct, p.structs.len()),
        (Table::Enum, p.enums.len()),
        (Table::Trait, p.traits.len()),
        (Table::Impl, p.impls.len()),
        (Table::Static, p.statics.len()),
    ] {
        (0..len).for_each(|i| row_tys(p, table, i, &mut nodes));
    }
    for d in p.constants.iter() {
        admission_nodes(&d.r#type, &mut nodes);
        let bounds = d.type_params.iter().flat_map(|q| &q.bounds);
        (bounds.flat_map(|b| b.types())).for_each(|t| value_nodes(t, &mut nodes));
    }
    for v in p.const_values.iter() {
        (v.r#const.args.iter()).for_each(|t| admission_nodes(t, &mut nodes));
    }
    // Check the structural part even when there is no constructor. The
    // literal checks the propositions after instantiating earlier fields.
    fn select(nodes: &[&Ty]) -> Option<Vec<Ty>> {
        let positions = nodes.iter().all(|t| proof_positions_ok(t));
        let named = |t: &&&Ty| matches!(t, Ty::Any { .. } | Ty::Value { .. });
        let values = nodes.iter().filter(named);
        positions.then(|| values.map(|&t| t.clone()).collect())
    }
    let empty = BodyTypes::default();
    let bodies: Vec<_> = library.unwrap_or(&empty).bodies(p).collect();
    let groups: Vec<_> = bodies.chunks(64).collect();
    let of_bodies = proverb_work::map_items(groups.len(), threads, |i| {
        let bodies: Vec<_> = groups[i].iter().map(|body| body.read()).collect();
        let mut nodes = vec![];
        bodies.iter().for_each(|body| stmt_tys(body, &mut nodes));
        select(&nodes)
    });
    let nodes = std::iter::once(select(&nodes)).chain(of_bodies);
    let Some(nodes) = nodes.collect::<Option<Vec<_>>>() else {
        return Err(super::error::CoreError::new(
            super::error::Rule::TypesTupleDependent,
            "proof positions must be increasing indices of logical terms",
        ));
    };
    let nodes = nodes.concat();
    let keys = static_keys(p);
    if nodes.is_empty() && keys.is_empty() {
        return Ok(Cow::Borrowed(p));
    }
    let k = Kernel::new(st, p);
    let mut defs: Vec<Definition> = vec![];
    for t in nodes.iter().filter(|t| matches!(t, Ty::Any { .. })) {
        let t = k.norm_ty(st, t);
        if let Some((skeleton, holes)) = any_skeleton(st, &t) {
            let name = any_const(&skeleton);
            if defs.iter().any(|d| d.name == name) {
                continue;
            }
            defs.push(any_definition(&skeleton, holes.len()));
        }
    }
    defs.extend(keys);
    if values {
        defs.extend(super::values::definitions(st, p, &value_args(&nodes)));
    }
    // The program may have one already: a snapshot type may name it, and
    // `snaps::complete` puts them in.
    let mut missing = vec![];
    for d in defs {
        match p
            .definitions
            .position(&d.name)
            .and_then(|i| p.definitions.get(i))
        {
            Some(e) if *e != d => {
                return Err(super::error::CoreError::new(
                    super::error::Rule::SyntaxDecls,
                    format!("`{}` is not the kernel's", d.name),
                ));
            }
            Some(_) => {}
            None => missing.push(d),
        }
    }
    if missing.is_empty() {
        return Ok(Cow::Borrowed(p));
    }
    let mut p = p.clone();
    p.definitions.extend(missing);
    Ok(Cow::Owned(p))
}

// ---------------------------------------------------------------------------
// The scope of a function body (`Stmt.openedScope`)

/// The names a body's `open`s bind, as type parameters with the bounds of
/// their binders and `?Discard` as their binders have it: what a
/// function's declarations answer for as for its own type parameters
/// (`core.any.open`).
fn opened_scope(st: &mut Store, mut s: &Stmt, out: &mut Vec<TyParam>) {
    loop {
        s = match s {
            Stmt::Var { rest, .. }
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
            | Stmt::Release { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::HoldCall { rest, .. }
            | Stmt::Enter { rest, .. } => rest,
            Stmt::Case { arms, .. } => {
                arms.iter().for_each(|a| opened_scope(st, &a.1.1, out));
                return;
            }
            Stmt::CasePlace { arms, .. } => {
                arms.iter().for_each(|a| opened_scope(st, &a.1, out));
                return;
            }
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                opened_scope(st, body, out);
                rest
            }
            Stmt::OpenAny {
                ty,
                types,
                logicals,
                body,
                ..
            } => {
                if let Ty::Any { binders, .. } = ty {
                    let cs: Vec<Ty> = types
                        .iter()
                        .map(|x| Ty::Param {
                            name: x.clone().into(),
                        })
                        .collect();
                    let ts: Vec<Tm> = logicals.iter().map(|x| mk::var(st, x)).collect();
                    out.extend(types.iter().zip(binders).map(|(x, b)| TyParam {
                        any_level: false,
                        name: x.clone().into(),
                        r#const: false,
                        ty: None,
                        bounds: bounds_at(st, &cs, &ts, &b.0),
                        maybe_linear: b.1.maybe_linear,
                        maybe_local: b.1.maybe_local,
                        copy: false,
                        phantom: false,
                        maybe_foreign: false,
                    }));
                }
                body
            }
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => return,
        };
    }
}

/// The type parameters a function body is checked under: the signature's,
/// then the names the body's `open`s bind.
pub fn fn_scope(st: &mut Store, sig: &FnSig, body: &Stmt) -> Vec<TyParam> {
    let mut scope = sig.type_params.clone();
    opened_scope(st, body, &mut scope);
    scope
}

/// Register the opaque constants referenced by snapshot inductives before
/// elaboration admits those inductives. Use the same normalization and
/// definitions as the final program check.
pub fn field_definitions(st: &mut Store, p: &Program, base: &Program) -> Vec<Definition> {
    let mut nodes = vec![];
    for d in p.structs.iter().skip(base.structs.len()) {
        collect(d.fields.iter().map(|f| &f.1), &mut nodes);
    }
    for d in p.enums.iter().skip(base.enums.len()) {
        collect(d.variants.iter().flat_map(|v| &v.1), &mut nodes);
    }
    // Only projection normalization is needed here. Constructing a
    // kernel would admit the entire library again on every elaboration,
    // including programs with no trait value fields.
    let impls = super::kernel::Impls::new(p, &[]);
    let mut seen = std::collections::BTreeSet::new();
    nodes
        .into_iter()
        .filter(|t| matches!(t, Ty::Any { .. }))
        .filter_map(|t| {
            let (s, holes) = {
                let t = impls.norm_ty(st, t);
                any_skeleton(st, &t)
            }?;
            (seen.insert(s.clone()) && base.definitions.position(&any_const(&s)).is_none())
                .then(|| any_definition(&s, holes.len()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::List;
    use super::*;

    #[test]
    fn sparse_library_nodes_preserve_client_order_and_tuple_errors() {
        let mut st = crate::chapter13::new_store();
        let fixture: crate::chapter13::Fixture = super::super::terms::with_store(&mut st, || {
            serde_json::from_str(include_str!(
                "../../../../../litmus-chapter13/erased-calls-cycle.reject.json"
            ))
            .unwrap()
        });
        let sig = fixture.program.erased_fns[0].1.0.clone();
        let body = |ty| Stmt::Var {
            x: "x".into(),
            ty,
            rest: Box::new(Stmt::RetPlaces {
                ps: vec![],
                gives: vec![],
            }),
        };
        let any = |name: &str| {
            body(Ty::Any {
                binders: List::new(),
                logicals: List::new(),
                body: Box::new(Ty::Param { name: name.into() }),
            })
        };
        let mut base = Program::default();
        for i in 0..128 {
            base.bodies.push((format!("skip{i}"), body(Ty::Bool)));
        }
        base.bodies.push(("ordinary".into(), any("first")));
        base.erased_fns
            .push(("inline".into(), (sig.clone(), Some(any("third")))));
        base.freeze();
        let index = BodyTypes::index(&base);
        let mut client = Program::default();
        client.bodies.push(("client".into(), any("second")));
        let invalid = body(Ty::Tuple {
            elems: List::new(),
            proofs: [1].into(),
        });
        client
            .erased_fns
            .push(("inline_client".into(), (sig, Some(invalid))));
        let p = client.after(&base);
        let full = BodyTypes::default();
        assert_eq!(index.bodies(&p).count(), 4);
        let project = |index: &BodyTypes| {
            let mut nodes = vec![];
            let bodies: Vec<_> = index.bodies(&p).map(BodyRef::read).collect();
            bodies.iter().for_each(|body| stmt_tys(body, &mut nodes));
            nodes.into_iter().cloned().collect::<Vec<_>>()
        };
        assert_eq!(project(&index), project(&full));
        let functions = super::super::functions::Functions::new(&p);
        for input in [None, Some(&index)] {
            let err = prepare_types(&functions, &mut st, &p, input, 2, true).unwrap_err();
            assert!(err.to_string().contains("proof positions"));
        }
    }
}
