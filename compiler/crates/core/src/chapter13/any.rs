//! Trait values (chapter 25) over the proof kernel: the parts of the
//! model's `CoreSpec.Context` and `CoreSpec.Kernel` that are about
//! `Any<|..| T>`, function for function.
//!
//! A trait value type's binders have no names. Its body writes type binder
//! `i` of the trait value type `d` levels out as the parameter
//! [`any_binder`]`(d, i)` and logical binder `j` as the variable
//! [`any_logical`]`(d, j)`. The bounds of a binder, the types of the
//! logical binders and the body all stand inside the binders.

use super::kernel::{Kernel, apps, c, lookup, record_fns, unit_ty};
use super::{
    AnyBinder, Bound, FnResult, FnSig, Len, LogicalTy, Mode, Operand, Program, RVal, RootPerm,
    Shape, Stmt, Target, Tm, Ty, TyParam, any_binder, any_binder_depth, any_binder_in, any_logical,
};
use crate::proof_kernel::{Definition, Term};
use std::borrow::Cow;

// ---------------------------------------------------------------------------
// Keys (`KTm.key`)

/// A name in a key, its length in bytes before it, so that a key reads in
/// one way whatever the name holds.
fn key_name(s: &str) -> String {
    format!("{}:{s}", s.len())
}

fn keys(ts: &[Tm]) -> String {
    ts.iter().map(|t| format!(" {}", t.key())).collect()
}

fn field_keys(fs: &[(String, Shape)]) -> String {
    fs.iter()
        .map(|(f, s)| format!(" {} {}", key_name(f), s.key()))
        .collect()
}

impl Tm {
    /// A text that two terms share exactly when they are one term. The
    /// name of the permission type of a logical trait value is built from
    /// such keys (`core.any.held`), as the model builds it.
    pub fn key(&self) -> String {
        match self {
            Tm::Var { x } => format!("(var {})", key_name(x)),
            Tm::Bound { i } => format!("(bound {i})"),
            Tm::Sort { u } => format!("(sort {u})"),
            Tm::Const { name, levels } => {
                let ls: String = levels.iter().map(|l| format!(" {l}")).collect();
                format!("(const {}{ls})", key_name(name))
            }
            Tm::App { f, a } => format!("(app {} {})", f.key(), a.key()),
            Tm::Lam { domain, body } => format!("(lam {} {})", domain.key(), body.key()),
            Tm::Pi { domain, body } => format!("(pi {} {})", domain.key(), body.key()),
            Tm::LetE { ty, value, body } => {
                format!("(let {} {} {})", ty.key(), value.key(), body.key())
            }
            Tm::Nat { n } => format!("(nat {n})"),
            Tm::Field { t, f } => format!("(field {} {})", t.key(), key_name(f)),
            Tm::SetField { t, f, v } => {
                format!("(set {} {} {})", t.key(), key_name(f), v.key())
            }
            Tm::Record { s, values } => format!("(record {}{})", s.key(), keys(values)),
            Tm::IsBool { t, value } => format!("(is {} {value})", t.key()),
            Tm::Variant { s, v, values } => {
                format!("(variant {} {}{})", s.key(), key_name(v), keys(values))
            }
            Tm::ShapeTy { s } => format!("(shape {})", s.key()),
            Tm::Cases { s, t, r, arms } => {
                format!("(cases {} {} {}{})", s.key(), t.key(), r.key(), keys(arms))
            }
            Tm::Model { t, r } => format!("(model {} {})", t.key(), r.key()),
            Tm::Unrepresented { what } => format!("(unrepresented {})", key_name(what)),
            Tm::Hole { id } => format!("(hole {id})"),
            Tm::Now { id, x } => format!("(now {id} {})", key_name(x)),
        }
    }

    /// A bound variable of the term points outside it, from `d` binders in.
    fn loose(&self, d: u32) -> bool {
        match self {
            Tm::Bound { i } => *i >= d,
            Tm::App { f, a } => f.loose(d) || a.loose(d),
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.loose(d) || body.loose(d + 1)
            }
            Tm::LetE { ty, value, body } => ty.loose(d) || value.loose(d) || body.loose(d + 1),
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.loose(d),
            Tm::SetField { t, v, .. } => t.loose(d) || v.loose(d),
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.loose(d) || values.iter().any(|v| v.loose(d))
            }
            Tm::ShapeTy { s } => s.loose(d),
            Tm::Cases { s, t, r, arms } => {
                s.loose(d) || t.loose(d) || r.loose(d) || arms.iter().any(|a| a.loose(d))
            }
            Tm::Model { t, r } => t.loose(d) || r.loose(d),
            _ => false,
        }
    }

    /// The term with every largest part that mentions no variable
    /// satisfying `p` (and is closed under its binders) replaced by a hole
    /// `_i`, the parts collected in order (`core.any.kernel`'s abstraction,
    /// for terms). The result does not change when a term is substituted
    /// for a variable that does not satisfy `p`.
    fn abstr(&self, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> Tm {
        if !self.any_var(p) && !self.loose(0) {
            holes.push(self.clone());
            return Tm::Var {
                x: format!("_{}", holes.len() - 1),
            };
        }
        let b = |t: &Tm, holes: &mut Vec<Tm>| Box::new(t.abstr(p, holes));
        match self {
            Tm::App { f, a } => {
                let f = b(f, holes);
                Tm::App { f, a: b(a, holes) }
            }
            Tm::Lam { domain, body } => {
                let domain = b(domain, holes);
                Tm::Lam {
                    domain,
                    body: b(body, holes),
                }
            }
            Tm::Pi { domain, body } => {
                let domain = b(domain, holes);
                Tm::Pi {
                    domain,
                    body: b(body, holes),
                }
            }
            Tm::LetE { ty, value, body } => {
                let ty = b(ty, holes);
                let value = b(value, holes);
                Tm::LetE {
                    ty,
                    value,
                    body: b(body, holes),
                }
            }
            Tm::Field { t, f } => Tm::Field {
                t: b(t, holes),
                f: f.clone(),
            },
            Tm::IsBool { t, value } => Tm::IsBool {
                t: b(t, holes),
                value: *value,
            },
            Tm::SetField { t, f, v } => {
                let t = b(t, holes);
                Tm::SetField {
                    t,
                    f: f.clone(),
                    v: b(v, holes),
                }
            }
            Tm::Record { s, values } => {
                let s = s.abstr(p, holes);
                Tm::Record {
                    s,
                    values: values.iter().map(|v| v.abstr(p, holes)).collect(),
                }
            }
            Tm::Variant { s, v, values } => {
                let s = s.abstr(p, holes);
                Tm::Variant {
                    s,
                    v: v.clone(),
                    values: values.iter().map(|v| v.abstr(p, holes)).collect(),
                }
            }
            Tm::ShapeTy { s } => Tm::ShapeTy {
                s: s.abstr(p, holes),
            },
            Tm::Cases { s, t, r, arms } => {
                let s = s.abstr(p, holes);
                let t = b(t, holes);
                let r = b(r, holes);
                Tm::Cases {
                    s,
                    t,
                    r,
                    arms: arms.iter().map(|a| a.abstr(p, holes)).collect(),
                }
            }
            Tm::Model { t, r } => {
                let t = b(t, holes);
                Tm::Model { t, r: b(r, holes) }
            }
            _ => self.clone(),
        }
    }
}

impl Shape {
    fn key(&self) -> String {
        match self {
            Shape::Scalar { r#type } => format!("(scalar {})", r#type.key()),
            Shape::Record { name, fields } => {
                format!("(record {}{})", key_name(name), field_keys(fields))
            }
            Shape::Enum { name, variants } => {
                format!("(enum {}{})", key_name(name), field_keys(variants))
            }
        }
    }

    fn loose(&self, d: u32) -> bool {
        match self {
            Shape::Scalar { r#type } => r#type.loose(d),
            Shape::Record { fields, .. }
            | Shape::Enum {
                variants: fields, ..
            } => fields.iter().any(|(_, s)| s.loose(d)),
        }
    }

    fn abstr(&self, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> Shape {
        let mut all = |fs: &[(String, Shape)]| {
            fs.iter()
                .map(|(f, s)| (f.clone(), s.abstr(p, holes)))
                .collect()
        };
        match self {
            Shape::Scalar { r#type } => Shape::Scalar {
                r#type: Box::new(r#type.abstr(p, holes)),
            },
            Shape::Record { name, fields } => Shape::Record {
                name: name.clone(),
                fields: all(fields),
            },
            Shape::Enum { name, variants } => Shape::Enum {
                name: name.clone(),
                variants: all(variants),
            },
        }
    }
}

impl LogicalTy {
    pub fn key(&self) -> String {
        match self {
            LogicalTy::Ty { r#type } => format!("(ty {})", r#type.key()),
            LogicalTy::Snap { s } => format!("(snap {})", s.key()),
            LogicalTy::Perm { name, indices } => {
                format!("(perm {}{})", key_name(name), keys(indices))
            }
            LogicalTy::Root { r } => match r {
                RootPerm::Abort => "(root abort)".into(),
                RootPerm::Heap => "(root heap)".into(),
                RootPerm::Globals => "(root globals)".into(),
            },
            LogicalTy::None => "(none)".into(),
            LogicalTy::Defined { r#type, value } => {
                format!("(defined {} {})", r#type.key(), value.key())
            }
        }
    }

    fn abstr(&self, p: &dyn Fn(&str) -> bool, holes: &mut Vec<Tm>) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: r#type.abstr(p, holes),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap {
                s: s.abstr(p, holes),
            },
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| t.abstr(p, holes)).collect(),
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
    pub tm: &'a dyn Fn(usize, &Tm) -> Tm,
    pub lt: &'a dyn Fn(usize, &LogicalTy) -> LogicalTy,
}

impl Ty {
    /// A trait value type's body with the binders of the trait value type
    /// `d` levels out replaced (`core.any.type`): type binder `i` by
    /// `tys[i]`, and the logical binders by what `inst` does to a term and
    /// a logical type there. Entering a nested trait value type adds one
    /// level. This both opens a trait value (`core.any.open`, with the
    /// opened names) and types a construction (`core.any.construct`, with
    /// the witnesses).
    pub fn inst_any(&self, d: usize, tys: &[Ty], inst: &AnyInst<'_>) -> Ty {
        let one = |t: &Ty| Box::new(t.inst_any(d, tys, inst));
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| t.inst_any(d, tys, inst))
                .collect::<Vec<_>>()
        };
        let tms = |ts: &[Tm]| ts.iter().map(|t| (inst.tm)(d, t)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(elem),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice { elem: one(elem) },
            Ty::Tuple { elems } => Ty::Tuple { elems: all(elems) },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(args),
                indices: tms(indices),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params),
                ret: one(ret),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params),
                ret: one(ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => Ty::Assoc {
                r#trait: r#trait.clone(),
                name: name.clone(),
                args: all(args),
                indices: tms(indices),
            },
            Ty::Param { name } => (0..tys.len())
                .find(|i| any_binder(d, *i) == *name)
                .map_or_else(|| self.clone(), |i| tys[i].clone()),
            Ty::Logical { ty } => Ty::Logical {
                ty: (inst.lt)(d, ty),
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
                                let args =
                                    args.iter().map(|t| t.inst_any(d + 1, tys, inst)).collect();
                                (i.clone(), args)
                            })
                            .collect();
                        (bounds, *m)
                    })
                    .collect(),
                logicals: logicals.iter().map(|a| (inst.lt)(d + 1, a)).collect(),
                body: Box::new(body.inst_any(d + 1, tys, inst)),
            },
            _ => self.clone(),
        }
    }

    /// The type parameter or opened name `a` occurs in the type, or the
    /// logical variable `a` occurs in a term or logical type in it
    /// (`core.any.witness`, `core.any.exit`).
    pub fn mentions(&self, a: &str) -> bool {
        let is = |x: &str| x == a;
        let all = |ts: &[Ty]| ts.iter().any(|t| t.mentions(a));
        match self {
            Ty::Ptr { target: t } | Ty::Array { elem: t, .. } | Ty::Slice { elem: t } => {
                t.mentions(a)
            }
            Ty::Tuple { elems } => all(elems),
            Ty::Named { args, indices, .. } | Ty::Assoc { args, indices, .. } => {
                all(args) || indices.iter().any(|t| t.any_var(&is))
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                all(params) || ret.mentions(a)
            }
            Ty::Param { name } => name == a,
            Ty::Logical { ty } => ty.any_var(&is),
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                binders.iter().any(|b| b.0.iter().any(|e| all(&e.1)))
                    || logicals.iter().any(|l| l.any_var(&is))
                    || body.mentions(a)
            }
            _ => false,
        }
    }
}

/// A trait value type's body at the witnesses given (`core.any.construct`):
/// type binder `i` replaced by `cs[i]`, logical binder `j` by `ts[j]`, at
/// every level of nesting (`anyAt`).
pub fn any_at(cs: &[Ty], ts: &[Tm], body: &Ty) -> Ty {
    let terms = |d: usize| -> Vec<(String, Tm)> {
        ts.iter()
            .enumerate()
            .map(|(j, t)| (any_logical(d, j), t.clone()))
            .collect()
    };
    body.inst_any(
        0,
        cs,
        &AnyInst {
            tm: &|d, t| t.subst(&terms(d)),
            lt: &|d, a| a.subst(&terms(d)),
        },
    )
}

/// The bounds of a binder at the witnesses given (`boundsAt`).
pub fn bounds_at(cs: &[Ty], ts: &[Tm], bs: &[(String, Vec<Ty>)]) -> Vec<Bound> {
    bs.iter()
        .map(|b| Bound {
            r#trait: b.0.clone(),
            args: b.1.iter().map(|t| any_at(cs, ts, t)).collect(),
            indices: vec![],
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
                    })
                    .collect(),
                maybe_linear: *maybe_linear,
                copy: false,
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
        Ty::Tuple { elems: ts } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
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
        Ty::Tuple { elems } => Some(format!("({})", list(elems, holes)?)),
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
    pub fn any_lt(&self, t: &Ty) -> Option<LogicalTy> {
        let Ty::Any {
            binders,
            logicals,
            body,
        } = self.norm_ty(t)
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
            .map(|a| a.abstr(&binder, &mut tms).key())
            .collect();
        let b = b.abstr(&binder, &mut tms).key();
        Some(LogicalTy::Perm {
            name: format!("Any#|{}; {}| {b}", binders.join(", "), ls.join(", ")),
            indices: tys.iter().map(|t| self.image(t)).chain(tms).collect(),
        })
    }

    /// The snapshot type of a trait value type (`shapeOfTy`): a logical
    /// trait value is seen as a permission is (`core.any.held`); a run-time
    /// one has the opaque constant of its skeleton, applied to the snapshot
    /// types of the parts it abstracts (`core.any.kernel`).
    pub(super) fn any_shape(&self, t: &Ty, image: &dyn Fn(&Ty) -> Tm) -> Option<Shape> {
        let scalar = |t: Tm| {
            Some(Shape::Scalar {
                r#type: Box::new(t),
            })
        };
        if t.is_logical() {
            return scalar(unit_ty());
        }
        let (skeleton, holes) = any_skeleton(&self.norm_ty(t))?;
        scalar(apps(c(&any_const(&skeleton), &[]), holes.iter().map(image)))
    }

    /// The logical variable occurs in the logical type, or in the term
    /// (`core.any.witness`, `core.any.exit`).
    pub fn occurs(&self, x: &str, a: &LogicalTy) -> bool {
        a.any_var(&|y| y == x)
    }

    pub fn occurs_tm(&self, x: &str, t: &Tm) -> bool {
        t.any_var(&|y| y == x)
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

/// Every trait value type inside a type, itself included (`anyNodes`).
fn any_nodes<'t>(t: &'t Ty, out: &mut Vec<&'t Ty>) {
    match t {
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            any_nodes(t, out)
        }
        Ty::Tuple { elems: ts } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| any_nodes(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            params.iter().for_each(|t| any_nodes(t, out));
            any_nodes(ret, out)
        }
        Ty::Any { binders, body, .. } => {
            out.push(t);
            for b in binders {
                for e in &b.0 {
                    e.1.iter().for_each(|t| any_nodes(t, out));
                }
            }
            any_nodes(body, out)
        }
        _ => {}
    }
}

fn target_tys<'t>(f: &'t Target, out: &mut Vec<&'t Ty>) {
    out.extend(&f.types);
    if let super::Callee::Member { args, .. } = &f.callee {
        out.extend(args);
    }
}

fn rval_tys<'t>(r: &'t RVal, out: &mut Vec<&'t Ty>) {
    match r {
        RVal::Use {
            o: Operand::FnAddr { types, .. },
        } => out.extend(types),
        RVal::Call { f, .. } => target_tys(f, out),
        RVal::Struct { ty, .. } | RVal::Variant { ty, .. } | RVal::Array { elem: ty, .. } => {
            out.push(ty)
        }
        RVal::AnyMk { ty, witnesses, .. } => {
            out.push(ty);
            out.extend(witnesses)
        }
        _ => {}
    }
}

/// The types a body writes (`stmtTys`).
fn stmt_tys<'t>(mut s: &'t Stmt, out: &mut Vec<&'t Ty>) {
    loop {
        s = match s {
            Stmt::Var { ty, rest, .. } => {
                out.push(ty);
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
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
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
                out.push(ty);
                body
            }
            Stmt::AnyHold {
                ty,
                witnesses,
                rest,
                ..
            } => {
                out.push(ty);
                out.extend(witnesses);
                rest
            }
            _ => return,
        };
    }
}

fn sig_tys<'t>(sig: &'t FnSig, out: &mut Vec<&'t Ty>) {
    out.extend(sig.params.iter().map(|q| &q.1.1));
    match &sig.ret {
        FnResult::Owned { ty } => out.push(ty),
        FnResult::Places { components } => out.extend(components.iter().map(|c| &c.1)),
    }
}

/// The program with the kernel's constant for each trait value type it
/// writes (`core.any.kernel`), one per skeleton, and the permission type of
/// each logical trait value type (`core.any.held`), linear exactly when its
/// body is (`Program.withAnyTypes`). A skeleton does not change under
/// substitution, so the types a program writes give every constant its
/// checking needs. A program that writes no trait value type is itself.
pub fn with_any_types(p: &Program) -> Cow<'_, Program> {
    let record_fns: Vec<(String, FnSig)> = p.records.iter().flat_map(record_fns).collect();
    let mut tys = vec![];
    let sigs = p
        .fns
        .iter()
        .chain(&p.trusted)
        .chain(&record_fns)
        .map(|e| &e.1)
        .chain(p.erased_fns.iter().map(|e| &e.1.0));
    for sig in sigs {
        sig_tys(sig, &mut tys);
    }
    for d in &p.structs {
        tys.extend(d.fields.iter().map(|f| &f.1));
    }
    for d in &p.enums {
        tys.extend(d.variants.iter().flat_map(|v| &v.1));
    }
    for t in &p.traits {
        for m in &t.members {
            sig_tys(&m.1, &mut tys);
        }
    }
    tys.extend(p.impls.iter().map(|i| &i.ty));
    tys.extend(p.statics.iter().map(|d| &d.ty));
    for (_, body) in &p.bodies {
        stmt_tys(body, &mut tys);
    }
    for (_, (_, body)) in &p.erased_fns {
        if let Some(body) = body {
            stmt_tys(body, &mut tys);
        }
    }
    let mut nodes = vec![];
    tys.into_iter().for_each(|t| any_nodes(t, &mut nodes));
    if nodes.is_empty() {
        return Cow::Borrowed(p);
    }
    let k = Kernel::new(p);
    let mut defs: Vec<Definition> = vec![];
    let mut held: Vec<(String, bool)> = vec![];
    for t in nodes {
        let t = k.norm_ty(t);
        if let Some((skeleton, holes)) = any_skeleton(&t) {
            let name = any_const(&skeleton);
            if !defs.iter().any(|d| d.name == name) && !p.definitions.iter().any(|d| d.name == name)
            {
                defs.push(any_definition(&skeleton, holes.len()));
            }
        }
        if let (Ty::Any { body, .. }, Some(LogicalTy::Perm { name, .. })) = (&t, k.any_lt(&t))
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
    Cow::Owned(p)
}

// ---------------------------------------------------------------------------
// The scope of a function body (`Stmt.openedScope`)

/// The names a body's `open`s bind, as type parameters with the bounds of
/// their binders and `?Discard` as their binders have it: what a
/// function's declarations answer for as for its own type parameters
/// (`core.any.open`).
fn opened_scope(mut s: &Stmt, out: &mut Vec<TyParam>) {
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
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Hold { rest, .. }
            | Stmt::Release { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::HoldCall { rest, .. }
            | Stmt::Enter { rest, .. }
            | Stmt::AnyHold { rest, .. } => rest,
            Stmt::Case { arms, .. } => {
                arms.iter().for_each(|a| opened_scope(&a.1.1, out));
                return;
            }
            Stmt::CasePlace { arms, .. } => {
                arms.iter().for_each(|a| opened_scope(&a.1, out));
                return;
            }
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                opened_scope(body, out);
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
                    let ts: Vec<Tm> = logicals.iter().map(|x| Tm::Var { x: x.clone() }).collect();
                    out.extend(types.iter().zip(binders).map(|(x, b)| TyParam {
                        name: x.clone(),
                        bounds: bounds_at(&cs, &ts, &b.0),
                        maybe_linear: b.1,
                        copy: false,
                    }));
                }
                body
            }
            _ => return,
        };
    }
}

/// The type parameters a function body is checked under: the signature's,
/// then the names the body's `open`s bind.
pub fn fn_scope(sig: &FnSig, body: &Stmt) -> Vec<TyParam> {
    let mut scope = sig.type_params.clone();
    opened_scope(body, &mut scope);
    scope
}
