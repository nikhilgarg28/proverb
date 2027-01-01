//! The exact type of a run-time type (`mach.type`, `core.type.exact`,
//! `Kernel.exactTerm`): a value of the prelude's `ExactType` that says which
//! type it is, with all its arguments. The record of a stored value holds it,
//! since two types can have one snapshot type.
//!
//! It is a head, the name of the form or of the declaration, applied to the
//! type's arguments in order. An argument that is a value can depend on the
//! parts of the tuple types around it, so it is a function of the type that
//! holds them ([`Around`]), and the whole is a function of that type too: a
//! type parameter's is a variable, which is given the type that holds the
//! parts around the parameter.

use super::any::{any_skeleton, unknown_of};
use super::kernel::{ExactAs, apps, c, exact_name, unit_ty};
use super::terms::{Terms, View, bind_names, mk, shift, subst};
use super::{Form, Len, LogicalTy, Mode, Tm, Ty, ValueArg, any_binder_depth, const_types};
use proverb_store::terms::Store;

/// What computing an exact type reads.
pub trait Declarations {
    /// A const argument's number.
    fn number(&self, st: &mut Store, n: &Len) -> Tm;
    /// The snapshot of an argument for a const parameter of the type `t`.
    fn argument(&self, st: &mut Store, t: &Ty, a: &std::sync::Arc<ValueArg>) -> Tm;
    /// A closed inductive whose carrier cannot be given to ExactType.Value.
    fn large_inductive(&self, name: &str) -> bool;
    /// `t` with its associated types resolved where they are known.
    fn normal(&self, st: &mut Store, t: &Ty) -> Ty;
    /// The form `f` with what `Snap` and `ModelOf` do at known types done
    /// ([`super::form::normal`]).
    fn normal_form(&self, st: &mut Store, f: &Form) -> Form;
    /// The type variable that the associated type `t` of a type parameter is
    /// ([`super::kernel::assoc_name`]).
    fn assoc_var(&self, st: &mut Store, t: &Ty) -> Option<String>;
    /// The parameters of the struct `name` that are values and no proofs, as
    /// positions among its logical parameters (`Kernel.valueArgs`).
    fn values(&self, name: &str) -> Vec<usize>;
    /// The type of each of those at the instance `t` of the struct; none where
    /// one is not known.
    fn value_types(&self, st: &mut Store, t: &Ty) -> Option<Vec<Tm>>;
    /// The snapshot type of `t`.
    fn image(&self, st: &mut Store, t: &Ty) -> Tm;
}

/// What a built-in form of type is named by (`ExactHead.number`). The name of
/// a declaration is 256 or more ([`name_number`]).
#[derive(Clone, Copy)]
enum Head {
    Int = 2,
    Bool = 3,
    Char = 4,
    Float = 5,
    Str = 6,
    Never = 7,
    Ptr = 8,
    Array = 9,
    Slice = 10,
    Tuple = 11,
    FnPtr = 12,
    ExternFn = 13,
    Any = 14,
    Logical = 15,
    Proof = 16,
    Static = 17,
}

/// A path as a number, 256 or more: its bytes in base 256, after a 1
/// (`Kernel.nameNumber`).
fn name_number(path: &str) -> num_bigint::BigUint {
    let digits = [&[1], path.as_bytes()].concat();
    num_bigint::BigUint::from_bytes_be(&digits)
}

/// The type of the variable for a type parameter's exact type, a function of
/// the type that holds the parts around the parameter
/// (`Kernel.exactVarType`).
pub fn exact_var_type(st: &mut Store) -> Tm {
    let (types, exact) = (mk::sort(st, 1), c(st, "ExactType", &[]));
    mk::pi(st, types, exact)
}

const OUTER: &str = "%outer";
const AROUND: &str = "%around";
const PART: &str = "%part";

/// The variable for part `n` of the tuple types around a type, counted from
/// the outermost.
fn part_name(n: usize) -> String {
    format!("{PART}{n}")
}

fn is_part(x: &str) -> bool {
    x.starts_with(PART)
}

/// `fun x : domain => body`, where `body` mentions `x` as a variable
/// (`Kernel.lamName`).
fn lam_name(st: &mut Store, x: &str, domain: Tm, body: Tm) -> Tm {
    let x = st.sym(x);
    let body = shift(st, body, 1);
    let body = bind_names(st, body, &[(x, 0)], 0);
    mk::lam(st, domain, body)
}

/// The parts of the tuple types around a type that the exact types of its
/// arguments are functions of (`Kernel.Around`).
#[derive(Clone)]
struct Around {
    /// The type that holds them, `()` where there are none.
    holds: Tm,
    /// Each with its variable, its snapshot type, which may mention those
    /// before it, and what it is in the value of `holds`, the variable
    /// [`AROUND`].
    parts: Vec<(String, Tm, Tm)>,
    /// The number of parts of the tuple types around the type, held or not.
    next: usize,
}

impl Around {
    /// No parts, and `holds` for the type that holds them.
    fn of(holds: Tm) -> Around {
        Around {
            holds,
            parts: vec![],
            next: 0,
        }
    }

    /// `t`, which may mention the parts, as a function of what holds them.
    fn close(&self, st: &mut Store, t: Tm) -> Tm {
        let over = (self.parts.iter().rev()).fold(t, |b, (x, a, _)| lam_name(st, x, *a, b));
        let body = apps(st, over, self.parts.iter().map(|p| p.2));
        lam_name(st, AROUND, self.holds, body)
    }

    /// With one more part, of the snapshot type `a` in the universe `u`: the
    /// pairs of what holds the others and one of `a` there.
    fn extend(&mut self, st: &mut Store, x: String, a: Tm, u: u32) {
        let family = self.close(st, a);
        let around = mk::var(st, AROUND);
        let holds = self.holds;
        let of = |st: &mut Store, f: &str, last: Option<Tm>| {
            let f = c(st, f, &[1, u]);
            apps(st, f, [holds, family].into_iter().chain(last))
        };
        let (first, second) = (
            of(st, "PSigma.fst", Some(around)),
            of(st, "PSigma.snd", Some(around)),
        );
        self.holds = of(st, "PSigma", None);
        let name = st.sym(AROUND);
        for (_, _, t) in &mut self.parts {
            *t = subst(st, *t, &[(name, first)]);
        }
        self.parts.push((x, a, second));
    }
}

/// One computation of an exact type.
struct Walk<'a, D> {
    d: &'a D,
    st: &'a mut Store,
    /// What stands for the exact type of an associated type of another, which
    /// no variable is for.
    unnamed: Option<Tm>,
}

impl<D: Declarations> Walk<'_, D> {
    fn name(&mut self, n: impl ToString) -> Tm {
        let (name, n) = (c(self.st, "ExactType.Name", &[]), mk::nat(self.st, n));
        mk::app(self.st, name, n)
    }

    fn apply(&mut self, f: Tm, xs: impl IntoIterator<Item = Tm>) -> Tm {
        let apply = c(self.st, "ExactType.Apply", &[]);
        (xs.into_iter()).fold(f, |f, x| apps(self.st, apply, [f, x]))
    }

    fn head(&mut self, h: Head, xs: impl IntoIterator<Item = Tm>) -> Tm {
        let h = self.name(h as u32);
        self.apply(h, xs)
    }

    /// The value `t` of the type `a`, both of which may mention the parts.
    fn value(&mut self, around: &Around, a: Tm, t: Tm) -> Tm {
        let value = c(self.st, "ExactType.Value", &[]);
        let (a, t) = (around.close(self.st, a), around.close(self.st, t));
        apps(self.st, value, [around.holds, a, t])
    }

    fn number(&mut self, n: &Len) -> Tm {
        let (nat, n) = (c(self.st, "Nat", &[]), self.d.number(self.st, n));
        let none = Around::of(unit_ty(self.st));
        self.value(&none, nat, n)
    }

    fn all(&mut self, around: &Around, ts: &[Ty]) -> Vec<Tm> {
        ts.iter().map(|t| self.of(around, t)).collect()
    }

    fn of(&mut self, around: &Around, t: &Ty) -> Tm {
        let t = &self.d.normal(self.st, t);
        match t {
            Ty::Int {
                width,
                signed,
                size,
            } => {
                let is = [*width, u32::from(*signed), u32::from(*size)].map(|n| self.name(n));
                self.head(Head::Int, is)
            }
            Ty::Bool => self.head(Head::Bool, []),
            Ty::Char => self.head(Head::Char, []),
            Ty::Float { width } => {
                let width = self.name(width);
                self.head(Head::Float, [width])
            }
            Ty::Str => self.head(Head::Str, []),
            Ty::Never => self.head(Head::Never, []),
            Ty::Ptr { target } => {
                let target = self.of(around, target);
                self.head(Head::Ptr, [target])
            }
            Ty::Static { target } => {
                let target = self.of(around, target);
                self.head(Head::Static, [target])
            }
            Ty::Slice { elem } => {
                let elem = self.of(around, elem);
                self.head(Head::Slice, [elem])
            }
            Ty::Array { elem, len } => {
                let is = [self.of(around, elem), self.number(len)];
                self.head(Head::Array, is)
            }
            Ty::Const { arg } => self.number(arg),
            Ty::Value { r#type, arg } => {
                let ty = self.d.image(self.st, r#type);
                let term = self.d.argument(self.st, r#type, arg);
                let none = Around::of(unit_ty(self.st));
                self.value(&none, ty, term)
            }
            Ty::Param { name } if any_binder_depth(name).is_none() => {
                let of = mk::var(self.st, &exact_name(name));
                mk::app(self.st, of, around.holds)
            }
            // which values an associated type of a parameter mentions is not
            // known before the parameter is, so it is at no part of a tuple
            Ty::Assoc { indices, .. } if !indices.iter().any(|i| i.any_var(self.st, &is_part)) => {
                match self.d.assoc_var(self.st, t) {
                    Some(name) => {
                        let of = mk::var(self.st, &exact_name(&name));
                        let at = indices.iter().copied().chain([around.holds]);
                        apps(self.st, of, at)
                    }
                    None => self.unnamed.unwrap_or_else(|| self.unknown(t)),
                }
            }
            Ty::FnPtr { modes, params, ret } | Ty::ExternFn { modes, params, ret } => {
                // the modes as one number, in base 3 after a 1
                let modes = modes.iter().fold(num_bigint::BigUint::from(1u32), |n, m| {
                    let m = match m {
                        Mode::Val => 0u32,
                        Mode::Shr => 1,
                        Mode::Mut => 2,
                    };
                    n * 3u32 + m
                });
                let mut is = vec![self.name(modes)];
                is.extend(self.all(around, params));
                is.push(self.of(around, ret));
                let head = match t {
                    Ty::ExternFn { .. } => Head::ExternFn,
                    _ => Head::FnPtr,
                };
                self.head(head, is)
            }
            // a type of the logic is told apart by which type it is to the
            // kernel, and by its form where that is not all
            Ty::Logical { ty, form } => match as_term(self.st, ty) {
                Some(a) if !t.any_name(self.st, &is_part) => {
                    // A logical type is not a value argument. In the
                    // eligibility check only, it can stand for a type at
                    // any level. Never substitute this sentinel in a record.
                    if let Some(unnamed) = self.unnamed {
                        return unnamed;
                    }
                    // A phantom type argument names this inductive without
                    // storing a value of it. Keep the logical head and form
                    // so a type name cannot alias an ordinary data type.
                    let identity = if let View::Const { name, levels } = self.st.tm_view(a)
                        && self.st.items(levels).is_empty()
                        && self.d.large_inductive(self.st.name(name))
                    {
                        self.name(name_number(self.st.name(name)))
                    } else {
                        let of = Around::of(a);
                        let (unit, star) = (unit_ty(self.st), c(self.st, "PUnit.unit", &[1]));
                        self.value(&of, unit, star)
                    };
                    let is = [identity, self.form(around, form)];
                    self.head(Head::Logical, is)
                }
                _ => self.unknown(t),
            },
            Ty::Any { .. } => match any_skeleton(self.st, t) {
                Some((skeleton, holes)) => {
                    let mut is = vec![self.name(name_number(&skeleton))];
                    is.extend(self.all(around, &holes));
                    self.head(Head::Any, is)
                }
                None => self.unknown(t),
            },
            Ty::Named {
                name,
                args,
                indices,
                ..
            } => {
                let values = self.d.values(name);
                let types = match values.is_empty() {
                    true => Some(vec![]),
                    false => self.d.value_types(self.st, t),
                };
                let Some(types) = types else {
                    return self.unknown(t);
                };
                let mut is = self.all(around, args);
                for (i, a) in values.into_iter().zip(types) {
                    is.push(self.value(around, a, indices[i]));
                }
                let head = self.name(name_number(name));
                self.apply(head, is)
            }
            Ty::Tuple { elems, proofs } => self.tuple(around, elems, proofs),
            Ty::Param { .. } | Ty::Assoc { .. } => self.unknown(t),
        }
    }

    fn unknown(&mut self, t: &Ty) -> Tm {
        unknown_of(self.st, "the exact type", t)
    }

    /// The exact type of a form that [`Declarations::normal_form`] gives
    /// (`core.type.logical`).
    fn form(&mut self, around: &Around, f: &Form) -> Tm {
        if let Some(of) = form_variable(self.d, self.st, f) {
            return apps(self.st, of, [around.holds]);
        }
        match f {
            Form::Plain => self.name(0),
            Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } => {
                let of = self.of(around, ty);
                self.form_of(f, of)
            }
            Form::Parts { forms } => {
                let is: Vec<Tm> = forms.iter().map(|f| self.form(around, f)).collect();
                let head = self.name(4);
                self.apply(head, is)
            }
        }
    }

    /// The exact type of the form `f`, one of a single type, whose exact type
    /// is `of`.
    fn form_of(&mut self, f: &Form, of: Tm) -> Tm {
        let head = self.name(match f {
            Form::Snap { .. } => 1,
            Form::Model { .. } => 2,
            _ => 3,
        });
        self.apply(head, [of])
    }

    /// Each part after a number that says whether the type that holds the
    /// parts has it, in bit 0, and whether it names part `j`, in bit `j + 1`.
    fn tuple(&mut self, around: &Around, elems: &[Ty], proofs: &[usize]) -> Tm {
        let n = around.next;
        let named = parts_named(self.d, self.st, n, elems, proofs);
        let parts: Vec<Ty> = (0..elems.len())
            .map(|i| Ty::tuple_element_named(self.st, elems, i, &|k| part_name(n + k)))
            .collect();
        // held are the proofs, the parts that a later one names, and those
        // that the snapshot type of a part that is held mentions
        let mut held: Vec<bool> = (0..elems.len()).map(|i| proofs.contains(&i)).collect();
        for j in (0..elems.len()).rev() {
            let x = part_name(n + j);
            held[j] |= named.iter().any(|js| js.contains(&j))
                || (j + 1..elems.len()).any(|i| held[i] && parts[i].mentions(self.st, &x));
        }
        let mut around = Around {
            next: n + elems.len(),
            ..around.clone()
        };
        let mut is = vec![];
        for (i, t) in parts.iter().enumerate() {
            let mut mark = num_bigint::BigUint::from(u32::from(held[i]));
            for j in &named[i] {
                mark.set_bit(*j as u64 + 1, true);
            }
            is.push(self.name(mark));
            let is_proof = proofs.contains(&i);
            is.push(if is_proof {
                let (prop, a) = (mk::sort(self.st, 0), self.d.image(self.st, t));
                let a = self.value(&around, prop, a);
                self.head(Head::Proof, [a])
            } else {
                self.of(&around, t)
            });
            if held[i] {
                let a = self.d.image(self.st, t);
                around.extend(self.st, part_name(n + i), a, u32::from(!is_proof));
            }
        }
        self.head(Head::Tuple, is)
    }
}

/// A logical type as a term, where it has one (`KTy.asType`).
pub(super) fn as_term(st: &mut Store, a: &LogicalTy) -> Option<Tm> {
    match a {
        LogicalTy::Ty { r#type } => Some(*r#type),
        LogicalTy::Snap { s } => Some(s.as_type(st)),
        LogicalTy::Defined { r#type, .. } => as_term(st, r#type),
        LogicalTy::None => None,
    }
}

/// `t` mentions the variable `x`, a part of a tuple type around it, other than
/// in an argument that is a proof (`Kernel.namesPart`).
fn names_part(d: &impl Declarations, st: &Store, x: &str, t: &Ty) -> bool {
    let is = |y: &str| y == x;
    let any = |ts: &[Ty]| ts.iter().any(|t| names_part(d, st, x, t));
    match t {
        Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
            names_part(d, st, x, t)
        }
        Ty::Array { elem, .. } => names_part(d, st, x, elem) || any(const_types(t)),
        Ty::Const { .. } | Ty::Value { .. } => any(const_types(t)),
        Ty::Tuple { elems, .. } => any(elems),
        Ty::Named {
            name,
            args,
            indices,
            ..
        } => any(args) || (d.values(name).iter()).any(|i| indices[*i].any_var(st, &is)),
        Ty::Assoc { args, indices, .. } => any(args) || indices.iter().any(|t| t.any_var(st, &is)),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            any(params) || names_part(d, st, x, ret)
        }
        Ty::Logical { .. } => t.any_name(st, &is),
        Ty::Any {
            binders,
            logicals,
            body,
        } => {
            binders.iter().any(|b| {
                b.0.iter()
                    .any(|b| b.types().any(|t| names_part(d, st, x, t)))
            }) || logicals.iter().any(|a| a.any_var(st, &is))
                || names_part(d, st, x, body)
        }
        _ => false,
    }
}

/// For each part of the tuple type of `elems` the parts before it that it
/// names, as positions. A part that is a proof is never named. The variables
/// of the parts are numbered from `n` (`Kernel.partsNamed`).
pub(super) fn parts_named(
    d: &impl Declarations,
    st: &mut Store,
    n: usize,
    elems: &[Ty],
    proofs: &[usize],
) -> Vec<Vec<usize>> {
    (0..elems.len())
        .map(|i| {
            let t = Ty::tuple_element_named(st, elems, i, &|k| part_name(n + k));
            (0..i)
                .filter(|j| !proofs.contains(j) && names_part(d, st, &part_name(n + j), &t))
                .collect()
        })
        .collect()
}

/// The type variable that `t` is, a type parameter or an associated type of
/// one, with its arguments that are values.
fn variable<'t>(d: &impl Declarations, st: &mut Store, t: &'t Ty) -> Option<(String, &'t [Tm])> {
    match t {
        Ty::Param { name } if any_binder_depth(name).is_none() => Some((name.to_string(), &[])),
        Ty::Assoc { indices, .. } => Some((d.assoc_var(st, t)?, indices)),
        _ => None,
    }
}

/// The variable that the exact type of the form `f` is where the type in it is
/// not known yet, a function as [`exact_of`]'s is.
fn form_variable(d: &impl Declarations, st: &mut Store, f: &Form) -> Option<Tm> {
    let (x, t) = match f {
        Form::Plain | Form::Parts { .. } => return None,
        Form::Snap { ty } => (ExactAs::Snap, ty),
        Form::Model { ty } => (ExactAs::Model, ty),
        Form::Itself { ty } => (ExactAs::Argument, ty),
    };
    let (a, indices) = variable(d, st, t)?;
    let of = mk::var(st, &x.name(&a));
    Some(apps(st, of, indices.iter().copied()))
}

/// The exact type of `t`, a function of the type that holds the parts of the
/// tuple types around it, of which `t` mentions none (`Kernel.exactTerm`).
/// `unnamed` stands for that of an associated type of another, which no
/// variable is for.
pub fn exact_of(d: &impl Declarations, st: &mut Store, t: &Ty, unnamed: Option<Tm>) -> Tm {
    let t = &d.normal(st, t);
    // a variable is that function itself
    if let Some((x, indices)) = variable(d, st, t) {
        let x = mk::var(st, &exact_name(&x));
        return apps(st, x, indices.iter().copied());
    }
    let around = Around::of(mk::var(st, OUTER));
    let of = Walk { d, st, unnamed }.of(&around, t);
    let types = mk::sort(st, 1);
    lam_name(st, OUTER, types, of)
}

/// The exact type of the form `f`, as [`exact_of`] gives a type's
/// (`core.type.logical`, `Kernel.exactForm`). `known` is a type with what
/// [`exact_of`] gives for it: `f` is mostly a form of that type.
fn exact_form(d: &impl Declarations, st: &mut Store, f: &Form, known: (&Ty, Tm)) -> Tm {
    let f = &d.normal_form(st, f);
    // as in [`exact_of`]: a variable is that function itself
    if let Some(x) = form_variable(d, st, f) {
        return x;
    }
    let (types, unnamed) = (mk::sort(st, 1), None);
    if let Form::Snap { ty } | Form::Model { ty } | Form::Itself { ty } = f
        && **ty == *known.0
        && let View::Lam { body, .. } = st.tm_view(known.1)
    {
        let of = Walk { d, st, unnamed }.form_of(f, body);
        return mk::lam(st, types, of);
    }
    let around = Around::of(mk::var(st, OUTER));
    let of = Walk { d, st, unnamed }.form(&around, f);
    lam_name(st, OUTER, types, of)
}

/// The exact types that [`ExactAs::ALL`] lists, at the type `t`
/// (`Kernel.exactTerms`).
pub fn exact_terms(d: &impl Declarations, st: &mut Store, t: &Ty) -> [Tm; 4] {
    let t = &d.normal(st, t);
    let itself = exact_of(d, st, t, None);
    ExactAs::ALL.map(|x| {
        let ty = || Box::new(t.clone());
        let form = match x {
            ExactAs::Itself => return itself,
            ExactAs::Snap => Form::Snap { ty: ty() },
            ExactAs::Model => Form::Model { ty: ty() },
            ExactAs::Argument => Form::Itself { ty: ty() },
        };
        exact_form(d, st, &form, (t, itself))
    })
}

/// Whether nothing in `t` can keep it from having an exact type, by its form
/// alone: it has no value among its arguments and no type of the logic. It
/// decides nothing, and saves asking the kernel about most types.
pub(super) fn always_exact(t: &Ty) -> bool {
    let all = |ts: &[Ty]| ts.iter().all(always_exact);
    match t {
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Str
        | Ty::Never
        | Ty::Const {
            arg: Len::Lit { .. },
        } => true,
        Ty::Value { arg, .. } => matches!(**arg, ValueArg::Data { .. }),
        Ty::Param { name } => any_binder_depth(name).is_none(),
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array {
            elem: t,
            len: Len::Lit { .. },
        } => always_exact(t),
        Ty::Named { args, indices, .. } => indices.is_empty() && all(args),
        Ty::Tuple { elems, .. } => all(elems),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            all(params) && always_exact(ret)
        }
        _ => false,
    }
}
