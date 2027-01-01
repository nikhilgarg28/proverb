//! The forms of the types of the logic (`core.type.logical`): which type of
//! the logic one is, where what it is to proofs does not say it.

use super::kernel::apart;
use super::{Form, Ty};
use proverb_store::terms::Store;

/// What the form of a type of the logic reads of a program.
pub trait Types {
    /// `t` with its associated types resolved where they are known, but for
    /// those in `seen`, which are being resolved.
    fn normal(&self, st: &mut Store, t: &Ty, seen: &[Ty]) -> Ty;
    /// The form of the model that the struct `t` declares itself, none for
    /// any other type.
    fn own_form(&self, st: &mut Store, t: &Ty) -> Option<Form>;
}

/// The form with everything done that `Snap` and `ModelOf` do at a type that
/// is known (`types.logical.snapshot`, `types.logical.model.structural`): two
/// types of the logic are one type if they are one to proofs and their forms
/// are one here (`Kernel.normForm`). `seen` also bounds how often a struct's
/// own model names another's.
pub fn normal(d: &impl Types, st: &mut Store, f: &Form, seen: &[Ty]) -> Form {
    let ty = |t: Ty| Box::new(t);
    let each = |st: &mut Store, ts: &[Ty], of: fn(Box<Ty>) -> Form| Form::Parts {
        forms: (ts.iter())
            .map(|t| normal(d, st, &of(ty(t.clone())), seen))
            .collect(),
    };
    match f {
        Form::Plain => Form::Plain,
        Form::Parts { forms } => Form::Parts {
            forms: forms.iter().map(|f| normal(d, st, f, seen)).collect(),
        },
        Form::Itself { ty: t } => match d.normal(st, t, seen) {
            Ty::Logical { form, .. } => form,
            Ty::Bool => Form::Plain,
            Ty::Tuple { elems, proofs } if apart(st, &elems, &proofs) => {
                each(st, &elems, |ty| Form::Itself { ty })
            }
            t => Form::Itself { ty: ty(t) },
        },
        Form::Snap { ty: t } => match d.normal(st, t, seen) {
            Ty::Logical { form, .. } => form,
            Ty::Bool => Form::Plain,
            // `usize` is the integer type of its width to proofs
            Ty::Int { width, signed, .. } => {
                let size = false;
                Form::Snap {
                    ty: ty(Ty::Int {
                        width,
                        signed,
                        size,
                    }),
                }
            }
            // the snapshot of a static's address is that of its value
            Ty::Static { target } => normal(d, st, &Form::Snap { ty: target }, seen),
            t => Form::Snap { ty: ty(t) },
        },
        Form::Model { ty: t } => match d.normal(st, t, seen) {
            Ty::Logical { form, .. } => form,
            Ty::Int { .. } | Ty::Char | Ty::Bool => Form::Plain,
            t @ Ty::Ptr { .. } => Form::Itself { ty: ty(t) },
            Ty::Static { target } => normal(d, st, &Form::Model { ty: target }, seen),
            Ty::Tuple { elems, proofs } if apart(st, &elems, &proofs) => {
                each(st, &elems, |ty| Form::Model { ty })
            }
            Ty::Array { elem, .. } | Ty::Slice { elem } => {
                each(st, &[*elem], |ty| Form::Model { ty })
            }
            t => match d.own_form(st, &t) {
                Some(Form::Plain) => Form::Plain,
                Some(f) if seen.len() < 64 => {
                    let seen: Vec<Ty> = seen.iter().cloned().chain([t]).collect();
                    normal(d, st, &f, &seen)
                }
                _ => Form::Model { ty: ty(t) },
            },
        },
    }
}
