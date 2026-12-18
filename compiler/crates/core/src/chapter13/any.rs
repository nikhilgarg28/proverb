//! Trait values (chapter 25) over the proof kernel: the parts of the
//! model's `CoreSpec.Context` and `CoreSpec.Kernel` that are about
//! `Any<|..| T>`, function for function.
//!
//! A trait value type's binders have no names. Its body writes type binder
//! `i` of the trait value type `d` levels out as the parameter
//! [`any_binder`]`(d, i)` and logical binder `j` as the variable
//! [`any_logical`]`(d, j)`. The bounds of a binder, the types of the
//! logical binders and the body all stand inside the binders.

use super::kernel::{Kernel, apps, c, lookup, unit_ty};
use super::terms::{ShapeView, Terms, View, mk};
use super::{
    AnyBinder, Bound, FnResult, FnSig, Len, LogicalTy, Mode, Operand, Program, RVal, RootPerm,
    Shape, Stmt, Target, Tm, Ty, TyParam, any_binder, any_binder_depth, any_binder_in, any_logical,
};
use crate::proof_kernel::{Definition, Term};
use proverb_store::terms::{Store, Sym};
use std::borrow::Cow;

// ---------------------------------------------------------------------------
// Keys (`KTm.key`)

/// A name in a key, its length in bytes before it, so that a key reads in
/// one way whatever the name holds.
fn key_name(s: &str) -> String {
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
    match st.tm_view(t) {
        View::Var { x } => format!("(var {})", n(x)),
        View::Bound { i } => format!("(bound {i})"),
        View::Sort { u } => format!("(sort {u})"),
        View::Const { name, levels } => {
            let ls: String = st.items(levels).iter().map(|l| format!(" {l}")).collect();
            format!("(const {}{ls})", n(name))
        }
        View::App { f, a } => format!("(app {} {})", k(f), k(a)),
        View::Lam { domain, body } => format!("(lam {} {})", k(domain), k(body)),
        View::Pi { domain, body } => format!("(pi {} {})", k(domain), k(body)),
        View::LetE { ty, value, body } => {
            format!("(let {} {} {})", k(ty), k(value), k(body))
        }
        View::Nat { n } => format!("(nat {})", st.name(n)),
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
        View::Cases { s, t, r, arms } => format!(
            "(cases {} {} {}{})",
            shape_key(st, s),
            k(t),
            k(r),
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
        ShapeView::Enum { name, variants } => format!(
            "(enum {}{})",
            key_name(st.name(name)),
            field_keys(st, &mk::parts_named(st, variants))
        ),
    }
}

/// The term with every largest part that mentions no variable satisfying
/// `p` (and is closed under its binders) replaced by a hole `_i`, the parts
/// collected in order (`core.any.kernel`'s abstraction, for terms). The
/// result does not change when a term is substituted for a variable that
/// does not satisfy `p`.
fn abstr(st: &mut Store, t: Tm, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> Tm {
    if !t.any_var(st, p) && st.info(t.0).closed() {
        holes.push(t);
        return mk::var(st, &format!("_{}", holes.len() - 1));
    }
    let mut b = |st: &mut Store, t: Tm| abstr(st, t, p, holes);
    let v = match st.tm_view(t) {
        View::App { f, a } => {
            let f = b(st, f);
            View::App { f, a: b(st, a) }
        }
        View::Lam { domain, body } => {
            let domain = b(st, domain);
            View::Lam {
                domain,
                body: b(st, body),
            }
        }
        View::Pi { domain, body } => {
            let domain = b(st, domain);
            View::Pi {
                domain,
                body: b(st, body),
            }
        }
        View::LetE { ty, value, body } => {
            let ty = b(st, ty);
            let value = b(st, value);
            View::LetE {
                ty,
                value,
                body: b(st, body),
            }
        }
        View::Field { t, f } => View::Field { t: b(st, t), f },
        View::IsBool { t, value } => View::IsBool { t: b(st, t), value },
        View::SetField { t, f, v } => {
            let t = b(st, t);
            View::SetField { t, f, v: b(st, v) }
        }
        View::Record { s, values } => {
            let s = abstr_shape(st, s, p, holes);
            let values = abstr_all(st, values, p, holes);
            View::Record { s, values }
        }
        View::Variant { s, v, values } => {
            let s = abstr_shape(st, s, p, holes);
            let values = abstr_all(st, values, p, holes);
            View::Variant { s, v, values }
        }
        View::ShapeTy { s } => View::ShapeTy {
            s: abstr_shape(st, s, p, holes),
        },
        View::Cases { s, t, r, arms } => {
            let s = abstr_shape(st, s, p, holes);
            let t = abstr(st, t, p, holes);
            let r = abstr(st, r, p, holes);
            let arms = abstr_all(st, arms, p, holes);
            View::Cases { s, t, r, arms }
        }
        View::Model { t, r } => {
            let t = b(st, t);
            View::Model { t, r: b(st, r) }
        }
        _ => return t,
    };
    st.tm(v)
}

fn abstr_all(
    st: &mut Store,
    ts: super::terms::Tms,
    p: &dyn Fn(&str) -> bool,
    holes: &mut Vec<Tm>,
) -> super::terms::Tms {
    let items: Vec<Tm> = st
        .tms_items(ts)
        .into_iter()
        .map(|t| abstr(st, t, p, holes))
        .collect();
    st.tms(&items)
}

fn abstr_shape(st: &mut Store, s: Shape, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> Shape {
    // A part that names an earlier field of its record (`in_record`) is
    // kept, as one that names a variable satisfying `p` is: taken out, it
    // would lose the field.
    let mut all = |st: &mut Store, fs: super::terms::Parts, in_record: bool| {
        let mut before: Vec<String> = vec![];
        let mut items: Vec<(Sym, Shape)> = vec![];
        for (f, s) in st.parts_items(fs) {
            let q = |x: &str| p(x) || before.iter().any(|g| g == x);
            items.push((f, abstr_shape(st, s, &q, holes)));
            if in_record {
                before.push(st.name(f).to_string());
            }
        }
        st.parts(&items)
    };
    let v = match st.shape_view(s) {
        ShapeView::Scalar { r#type } => ShapeView::Scalar {
            r#type: abstr(st, r#type, p, holes),
        },
        ShapeView::Proof { prop } => ShapeView::Proof {
            prop: abstr(st, prop, p, holes),
        },
        ShapeView::Record { name, fields } => ShapeView::Record {
            name,
            fields: all(st, fields, true),
        },
        ShapeView::Enum { name, variants } => ShapeView::Enum {
            name,
            variants: all(st, variants, false),
        },
    };
    st.shape(v)
}

impl LogicalTy {
    pub fn key(&self, st: &Store) -> String {
        match self {
            LogicalTy::Ty { r#type } => format!("(ty {})", key(st, *r#type)),
            LogicalTy::Snap { s } => format!("(snap {})", shape_key(st, *s)),
            LogicalTy::Perm { name, indices } => {
                format!("(perm {}{})", key_name(name), keys(st, indices))
            }
            LogicalTy::Root { r } => match r {
                RootPerm::Abort => "(root abort)".into(),
                RootPerm::Heap => "(root heap)".into(),
                RootPerm::Globals => "(root globals)".into(),
            },
            LogicalTy::Held { model } => format!("(held {})", key(st, *model)),
            LogicalTy::None => "(none)".into(),
            LogicalTy::Defined { r#type, value } => {
                format!("(defined {} {})", r#type.key(st), key(st, *value))
            }
        }
    }

    fn abstr(&self, st: &mut Store, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: abstr(st, *r#type, p, holes),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap {
                s: abstr_shape(st, *s, p, holes),
            },
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| abstr(st, *t, p, holes)).collect(),
            },
            _ => self.clone(),
        }
    }
}

// ---------------------------------------------------------------------------
// Types (`CTy.instAny`, `CTy.mentions`)

/// What replaces a trait value type's logical binders in a term and in a
/// logical type, by the level of the trait value type they are read at.
pub struct AnyInst<'a> {
    pub tm: &'a dyn Fn(&mut Store, usize, &Tm) -> Tm,
    pub lt: &'a dyn Fn(&mut Store, usize, &LogicalTy) -> LogicalTy,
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
            Ty::Array { elem, len } => Ty::Array {
                elem: one(st, elem),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: one(st, elem),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(st, elems),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(st, args),
                indices: tms(st, indices),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params),
                ret: one(st, ret),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(st, params),
                ret: one(st, ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => Ty::Assoc {
                r#trait: r#trait.clone(),
                name: name.clone(),
                args: all(st, args),
                indices: tms(st, indices),
            },
            Ty::Param { name } => (0..tys.len())
                .find(|i| any_binder(d, *i) == *name)
                .map_or_else(|| self.clone(), |i| tys[i].clone()),
            Ty::Logical { ty } => Ty::Logical {
                ty: (inst.lt)(st, d, ty),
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
                            .map(|(i, args)| {
                                let args = args
                                    .iter()
                                    .map(|t| t.inst_any(st, d + 1, tys, inst))
                                    .collect();
                                (i.clone(), args)
                            })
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

    /// The type parameter or opened name `a` occurs in the type, or the
    /// logical variable `a` occurs in a term or logical type in it
    /// (`core.any.witness`, `core.any.exit`).
    pub fn mentions(&self, st: &Store, a: &str) -> bool {
        let is = |x: &str| x == a;
        let all = |ts: &[Ty]| ts.iter().any(|t| t.mentions(st, a));
        match self {
            Ty::Ptr { target: t } | Ty::Array { elem: t, .. } | Ty::Slice { elem: t } => {
                t.mentions(st, a)
            }
            Ty::Tuple { elems, .. } => all(elems),
            Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
                all(args) || indices.iter().any(|t| t.any_var(st, &is))
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                all(params) || ret.mentions(st, a)
            }
            Ty::Param { name } => name == a,
            Ty::Logical { ty } => ty.any_var(st, &is),
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                binders.iter().any(|b| b.0.iter().any(|e| all(&e.1)))
                    || logicals.iter().any(|l| l.any_var(st, &is))
                    || body.mentions(st, a)
            }
            _ => false,
        }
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
pub fn bounds_at(st: &mut Store, cs: &[Ty], ts: &[Tm], bs: &[(String, Vec<Ty>)]) -> Vec<Bound> {
    bs.iter()
        .map(|b| Bound {
            r#trait: b.0.clone(),
            args: b.1.iter().map(|t| any_at(st, cs, ts, t)).collect(),
            indices: vec![],
            bindings: vec![],
        })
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
            name: any_binder_in(&p.name),
            ..p.clone()
        })
        .chain(bs.iter().enumerate().map(|(i, (bounds, maybe_linear))| {
            TyParam {
                name: any_binder(0, i),
                bounds: bounds
                    .iter()
                    .map(|(i, args)| Bound {
                        r#trait: i.clone(),
                        args: args.clone(),
                        indices: vec![],
                        bindings: vec![],
                    })
                    .collect(),
                maybe_linear: *maybe_linear,
                copy: false,
                phantom: false,
            }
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
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            mentions_any_binder(k, lvl, t)
        }
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            all(ts, lvl)
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            all(params, lvl) || mentions_any_binder(k, lvl, ret)
        }
        Ty::Any { binders, body, .. } => {
            binders
                .iter()
                .any(|b| b.0.iter().any(|e| all(&e.1, lvl + 1)))
                || mentions_any_binder(k, lvl + 1, body)
        }
        _ => false,
    }
}

/// The skeleton of a part of a trait value type, `k` trait value types in:
/// every largest part that mentions no binder is a hole, collected in
/// order; the rest is written out. None where a part that mentions a
/// binder has a form not given a kernel type yet: a logical binder, an
/// index term, a logical type, or an array length that is a parameter.
fn any_skeleton_at(k: usize, t: &Ty, holes: &mut Vec<Ty>) -> Option<String> {
    if !mentions_any_binder(k, 0, t) {
        holes.push(t.clone());
        return Some(format!("_{}", holes.len() - 1));
    }
    let list = |ts: &[Ty], holes: &mut Vec<Ty>| -> Option<String> {
        Some(
            ts.iter()
                .map(|t| any_skeleton_at(k, t, holes))
                .collect::<Option<Vec<_>>>()?
                .join(", "),
        )
    };
    match t {
        Ty::Param { name } => Some(name.clone()),
        Ty::Ptr { target } => Some(format!("Ptr<{}>", any_skeleton_at(k, target, holes)?)),
        Ty::Slice { elem } => Some(format!("[{}]", any_skeleton_at(k, elem, holes)?)),
        Ty::Array {
            elem,
            len: Len::Lit { n },
        } => Some(format!("[{}; {n}]", any_skeleton_at(k, elem, holes)?)),
        Ty::Tuple { elems, .. } => Some(format!("({})", list(elems, holes)?)),
        Ty::Named {
            name,
            args,
            indices,
        } if indices.is_empty() => Some(format!("{name}<{}>", list(args, holes)?)),
        Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        } if indices.is_empty() => Some(format!("{trait}::{name}<{}>", list(args, holes)?)),
        Ty::FnPtr { modes, params, ret } => {
            let ps = params
                .iter()
                .map(|t| any_skeleton_at(k, t, holes))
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
            let r = any_skeleton_at(k, ret, holes)?;
            Some(format!("fn({}) -> {r}", ps.join(", ")))
        }
        Ty::ExternFn { params, ret } => {
            let ps = list(params, holes)?;
            let r = any_skeleton_at(k, ret, holes)?;
            Some(format!("extern fn({ps}) -> {r}"))
        }
        Ty::Any {
            binders,
            logicals,
            body,
        } if logicals.is_empty() => any_skeleton_any(k, binders, body, holes),
        _ => None,
    }
}

/// A binder's bounds as a skeleton reads them, the bounds' arguments `k`
/// trait value types in.
fn binder_key(k: usize, b: &AnyBinder, holes: &mut Vec<Ty>) -> Option<String> {
    let bounds =
        b.0.iter()
            .map(|(i, args)| {
                let args = args
                    .iter()
                    .map(|t| any_skeleton_at(k, t, holes))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("{i}<{}>", args.join(", ")))
            })
            .collect::<Option<Vec<_>>>()?;
    let discard = if b.1 { "?Discard + " } else { "" };
    Some(format!("{discard}{}", bounds.join(" + ")))
}

fn any_skeleton_any(k: usize, bs: &[AnyBinder], body: &Ty, holes: &mut Vec<Ty>) -> Option<String> {
    let binders = bs
        .iter()
        .map(|b| binder_key(k + 1, b, holes))
        .collect::<Option<Vec<_>>>()?;
    let body = any_skeleton_at(k + 1, body, holes)?;
    Some(format!("Any<|{}| {body}>", binders.join(", ")))
}

/// The skeleton of a trait value type and the parts it abstracts, in order
/// (`core.any.kernel`).
pub fn any_skeleton(t: &Ty) -> Option<(String, Vec<Ty>)> {
    match t {
        Ty::Any {
            binders,
            logicals,
            body,
        } if logicals.is_empty() => {
            let mut holes = vec![];
            let s = any_skeleton_any(0, binders, body, &mut holes)?;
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
    let sort = || Box::new(Term::Sort { level: 1 });
    let mut r#type = Term::Sort { level: 1 };
    let mut value = Term::Constant {
        name: "PUnit".into(),
        levels: vec![1],
    };
    for _ in 0..n {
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
        name: any_const(skeleton),
        r#type,
        value,
        opaque_body: true,
    }
}

impl Kernel<'_> {
    /// The type a logical trait value has as a variable of `L`
    /// (`core.any.held`): a permission type named by the skeleton of its
    /// trait value type, indexed by what the skeleton abstracts: the
    /// snapshot types of the abstracted types, then the abstracted terms.
    /// The skeleton does not change under substitution, so the type of an
    /// instance is the instance of the type. None for any other type.
    pub fn any_lt(&self, st: &mut Store, t: &Ty) -> Option<LogicalTy> {
        let Ty::Any {
            binders,
            logicals,
            body,
        } = self.norm_ty(st, t)
        else {
            return None;
        };
        let Ty::Logical { ty: b } = *body else {
            return None;
        };
        let mut tys = vec![];
        let binders = binders
            .iter()
            .map(|b| binder_key(1, b, &mut tys))
            .collect::<Option<Vec<_>>>()?;
        let binder = |x: &str| x.starts_with("%any");
        let mut tms = vec![];
        let ls: Vec<String> = logicals
            .iter()
            .map(|a| a.abstr(st, &binder, &mut tms).key(st))
            .collect();
        let b = b.abstr(st, &binder, &mut tms).key(st);
        let images: Vec<Tm> = tys.iter().map(|t| self.image(st, t)).collect();
        Some(LogicalTy::Perm {
            name: format!("Any#|{}; {}| {b}", binders.join(", "), ls.join(", ")),
            indices: images.into_iter().chain(tms).collect(),
        })
    }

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
        let (skeleton, holes) = any_skeleton(&self.norm_ty(st, t))?;
        let args: Vec<Tm> = holes.iter().map(|h| image(st, h)).collect();
        let f = c(st, &any_const(&skeleton), &[]);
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
                .map(|b| index(&b.0))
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

/// Trait values and tuples with proof positions in written types,
/// including nested ones (`admissionNodes`).
fn admission_nodes<'t>(t: &'t Ty, out: &mut Vec<&'t Ty>) {
    match t {
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            admission_nodes(t, out)
        }
        Ty::Tuple { elems, proofs } => {
            if !proofs.is_empty() {
                out.push(t);
            }
            elems.iter().for_each(|t| admission_nodes(t, out));
        }
        Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| admission_nodes(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            params.iter().for_each(|t| admission_nodes(t, out));
            admission_nodes(ret, out)
        }
        Ty::Any { binders, body, .. } => {
            out.push(t);
            for b in binders {
                for e in &b.0 {
                    e.1.iter().for_each(|t| admission_nodes(t, out));
                }
            }
            admission_nodes(body, out)
        }
        _ => {}
    }
}

// Visit in model order and retain only types with work for admission.
// In particular, a body with many ordinary locals needs no temporary list.
fn collect<'t>(types: impl IntoIterator<Item = &'t Ty>, out: &mut Vec<&'t Ty>) {
    for ty in types {
        admission_nodes(ty, out);
    }
}

fn target_tys<'t>(f: &'t Target, out: &mut Vec<&'t Ty>) {
    collect(&f.types, out);
    if let super::Callee::Member { args, .. } = &f.callee {
        collect(args, out);
    }
}

fn rval_tys<'t>(r: &'t RVal, out: &mut Vec<&'t Ty>) {
    match r {
        RVal::Use {
            o: Operand::FnAddr { types, .. },
        } => collect(types, out),
        RVal::Call { f, .. } => target_tys(f, out),
        RVal::Struct { ty, .. } | RVal::Variant { ty, .. } | RVal::Array { elem: ty, .. } => {
            admission_nodes(ty, out)
        }
        RVal::AnyMk { ty, witnesses, .. } => {
            admission_nodes(ty, out);
            collect(witnesses, out)
        }
        _ => {}
    }
}

/// The types a body writes (`stmtTys`).
fn stmt_tys<'t>(mut s: &'t Stmt, out: &mut Vec<&'t Ty>) {
    loop {
        s = match s {
            Stmt::Var { ty, rest, .. } => {
                admission_nodes(ty, out);
                rest
            }
            Stmt::Assign { r, rest, .. } => {
                rval_tys(r, out);
                rest
            }
            Stmt::LetE { rest, .. }
            | Stmt::Take { rest, .. }
            | Stmt::Put { rest, .. }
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
            Stmt::HoldCall { f, rest, .. } | Stmt::Enter { f, rest, .. } => {
                target_tys(f, out);
                rest
            }
            Stmt::Case { arms, .. } => {
                arms.iter().for_each(|a| stmt_tys(&a.1.1, out));
                return;
            }
            Stmt::CasePlace { arms, .. } => {
                arms.iter().for_each(|a| stmt_tys(&a.1, out));
                return;
            }
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                stmt_tys(body, out);
                rest
            }
            Stmt::OpenAny { ty, body, .. } => {
                admission_nodes(ty, out);
                body
            }
            Stmt::AnyHold {
                ty,
                witnesses,
                rest,
                ..
            } => {
                admission_nodes(ty, out);
                collect(witnesses, out);
                rest
            }
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Abort { .. }
            | Stmt::Absurd { .. } => return,
        };
    }
}

impl FnSig {
    /// Parameter types followed by the owned result or each place result.
    pub(super) fn signature_types(&self) -> impl Iterator<Item = &Ty> {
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

/// The program with the kernel's constant for each trait value type it
/// writes (`core.any.kernel`), one per skeleton, and the permission type of
/// each logical trait value type (`core.any.held`), linear exactly when its
/// body is (`Program.prepareTypes`). A skeleton does not change under
/// substitution, so the types a program writes give every constant its
/// checking needs. A program that writes no trait value type is itself.
pub(super) fn prepare_types<'p>(
    st: &mut Store,
    p: &'p Program,
    record_fns: &[(String, FnSig)],
) -> super::check::Chk<Cow<'p, Program>> {
    let mut nodes = vec![];
    let sigs = p
        .fns
        .iter()
        .chain(&p.trusted)
        .chain(record_fns)
        .map(|e| &e.1)
        .chain(p.erased_fns.iter().map(|e| &e.1.0));
    for sig in sigs {
        collect(sig.signature_types(), &mut nodes);
    }
    for d in &p.structs {
        collect(d.fields.iter().map(|f| &f.1), &mut nodes);
    }
    for d in &p.enums {
        collect(d.variants.iter().flat_map(|v| &v.1), &mut nodes);
    }
    for t in &p.traits {
        for m in &t.members {
            collect(m.1.signature_types(), &mut nodes);
        }
    }
    collect(p.impls.iter().map(|i| &i.ty), &mut nodes);
    collect(p.statics.iter().map(|d| &d.ty), &mut nodes);
    for (_, body) in &p.bodies {
        stmt_tys(body, &mut nodes);
    }
    for (_, (_, body)) in &p.erased_fns {
        if let Some(body) = body {
            stmt_tys(body, &mut nodes);
        }
    }
    // Check the structural part even when there is no constructor. The
    // literal checks the propositions after instantiating earlier fields.
    for t in &nodes {
        if let Ty::Tuple { elems, proofs } = t
            && (!proofs.windows(2).all(|w| w[0] < w[1])
                || !proofs.iter().all(|&i| {
                    matches!(
                        elems.get(i),
                        Some(Ty::Logical {
                            ty: LogicalTy::Ty { .. }
                        })
                    )
                }))
        {
            return Err(super::error::CoreError::new(
                super::error::Rule::TypesTupleDependent,
                "proof positions must be increasing indices of logical terms",
            ));
        }
    }
    nodes.retain(|t| matches!(t, Ty::Any { .. }));
    if nodes.is_empty() {
        return Ok(Cow::Borrowed(p));
    }
    let k = Kernel::new(st, p);
    let mut defs: Vec<Definition> = vec![];
    let mut held: Vec<(String, bool)> = vec![];
    for t in nodes {
        let t = k.norm_ty(st, t);
        if let Some((skeleton, holes)) = any_skeleton(&t) {
            let name = any_const(&skeleton);
            if !defs.iter().any(|d| d.name == name) && !p.definitions.iter().any(|d| d.name == name)
            {
                defs.push(any_definition(&skeleton, holes.len()));
            }
        }
        if let (Ty::Any { body, .. }, Some(LogicalTy::Perm { name, .. })) = (&t, k.any_lt(st, &t))
            && let Ty::Logical { ty: b } = &**body
            && !held.iter().any(|e| e.0 == name)
            && lookup(&p.perms, name.as_str()).is_none()
        {
            let linear = matches!(b, LogicalTy::Perm { .. }) && k.is_linear(b);
            held.push((name, linear));
        }
    }
    let mut p = p.clone();
    p.definitions.extend(defs);
    p.perms.extend(held);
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
            | Stmt::Take { rest, .. }
            | Stmt::Put { rest, .. }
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
            | Stmt::Enter { rest, .. }
            | Stmt::AnyHold { rest, .. } => rest,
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
                        .map(|x| Ty::Param { name: x.clone() })
                        .collect();
                    let ts: Vec<Tm> = logicals.iter().map(|x| mk::var(st, x)).collect();
                    out.extend(types.iter().zip(binders).map(|(x, b)| TyParam {
                        name: x.clone(),
                        bounds: bounds_at(st, &cs, &ts, &b.0),
                        maybe_linear: b.1,
                        copy: false,
                        phantom: false,
                    }));
                }
                body
            }
            Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::Ret { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Abort { .. }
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
