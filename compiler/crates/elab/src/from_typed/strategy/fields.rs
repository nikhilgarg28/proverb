//! Fields of run-time structs and of tuples in the terms of a strategy
//! (`logic.strategy.term`).
//!
//! Core reads a field by its name from a term that says which struct it is,
//! as a variable does. A call does not, and is read through a `let` whose
//! type does: `let v: S = f(x); v.len`. A step puts one term in the place
//! of another, so a call where a variable was. The steps therefore work on
//! structs as the kernel has them: a value written out is nested pairs, and
//! a field is a projection, of any term. The statement of a lemma and the
//! body of a definition have them so already.
//!
//! `_` and the diagnostics know structs by name, so what a step leaves to
//! them is written with names again.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{
    ShapeView, Terms, View, instantiate, map_children, mk, shape_bound_below, shift_shape,
    unshift_shape,
};
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, Sym};

use super::super::term::{Tm, args_of, head};
use super::term::{Context, Logic, closed};

type Shape = c::terms::ShapeId;

/// What a run has read of the structs that its terms name.
#[derive(Default)]
pub(super) struct Fields {
    /// The projection that is the field of a struct, under a binder for the
    /// value.
    projections: FxMap<(Shape, Sym), Option<Tm>>,
    /// A value of a struct as a function of its fields.
    pairs: FxMap<Shape, Option<Tm>>,
    /// The struct whose type in the kernel is the pair of these, none where
    /// two have it.
    structs: FxMap<(Tm, Tm), Option<Shape>>,
    /// The structs that are in there.
    recorded: FxMap<Shape, ()>,
    /// Whether a term or a part of one names a struct, or is a projection or
    /// a pair of one.
    named: FxMap<Id, bool>,
    projected: FxMap<Id, bool>,
}

/// Whether `is` holds of `t` or of a part of it.
fn within(st: &Store, t: Id, seen: &mut FxMap<Id, bool>, is: &dyn Fn(&Store, Id) -> bool) -> bool {
    if let Some(known) = seen.get(&t) {
        return *known;
    }
    let mut found = is(st, t);
    if !found {
        let mut parts = vec![];
        st.children(t, &mut |part| parts.push(part));
        found = parts.into_iter().any(|part| within(st, part, seen, is));
    }
    seen.insert(t, found);
    found
}

const PAIR: &str = "PSigma.mk";
const FIRST: &str = "PSigma.fst";
const SECOND: &str = "PSigma.snd";

/// Whether the constant `t` is `which` of the pairs that structs are made of,
/// each of a field and the fields after it. A number of the machine is a pair
/// as well, of its value and a proof.
fn is_of_pairs(st: &Store, t: Tm, which: &str) -> bool {
    match st.tm_view(t) {
        View::Const { name, levels } => {
            st.name(name) == which && matches!(st.items(levels)[..], [_, 1])
        }
        _ => false,
    }
}

/// How many arguments of the constant `f` say of which type a pair is.
pub(super) fn types_of_pairs(st: &Store, f: Tm) -> usize {
    let is = [PAIR, FIRST, SECOND]
        .iter()
        .any(|which| is_of_pairs(st, f, which));
    if is { 2 } else { 0 }
}

/// What the projection `t` of a struct is of.
pub(super) fn projected_from(st: &Store, t: Tm) -> Option<Tm> {
    let [.., of] = of_pairs::<3>(st, t, FIRST).or_else(|| of_pairs(st, t, SECOND))?;
    Some(of)
}

fn of_pairs<const N: usize>(st: &Store, t: Tm, which: &str) -> Option<[Tm; N]> {
    args_of(st, t, which).filter(|_| is_of_pairs(st, head(st, t), which))
}

/// The binders between the context and a term, each by its type.
type Inner = Vec<Tm>;

impl Logic<'_, '_> {
    /// `t`, a term in `l`, with each struct as the kernel has it.
    pub fn projected(&mut self, l: &Context, t: Tm) -> Tm {
        self.projected_in(l, &mut vec![], t, &mut FxMap::default())
    }

    fn projected_in(
        &mut self,
        l: &Context,
        inner: &mut Inner,
        t: Tm,
        done: &mut FxMap<Tm, Tm>,
    ) -> Tm {
        let names = |st: &Store, id: Id| {
            let is = |view| matches!(view, View::Field { .. } | View::Record { .. });
            c::terms::is_tm(st, id) && is(st.tm_view(id.into()))
        };
        if !within(self.st, t.0, &mut self.fields.named, &names) {
            return t;
        }
        if let Some(u) = done.get(&t) {
            return *u;
        }
        let u = match self.st.tm_view(t) {
            View::Field { t: of, f } => {
                let value = self.projected_in(l, inner, of, done);
                let read = self
                    .struct_of(l, inner, of)
                    .and_then(|s| self.projection(l, s, f));
                match read {
                    Some(read) => instantiate(self.st, read, value),
                    None => self.st.tm(View::Field { t: value, f }),
                }
            }
            View::Record { s, values } => {
                let values = self.st.tms_items(values).into_iter();
                let values: Vec<Tm> = values
                    .map(|v| self.projected_in(l, inner, v, done))
                    .collect();
                match self.pairs(l, s) {
                    Some(pairs) => {
                        values
                            .into_iter()
                            .fold(pairs, |of, value| match self.st.tm_view(of) {
                                View::Lam { body, .. } => instantiate(self.st, body, value),
                                _ => mk::app(self.st, of, value),
                            })
                    }
                    None => {
                        let values = self.st.tms(&values);
                        self.st.tm(View::Record { s, values })
                    }
                }
            }
            _ => self.map(inner, t, &mut |logic, inner, part| {
                logic.projected_in(l, inner, part, done)
            }),
        };
        // the same term is another one under other binders
        if closed(self.st, t) {
            done.insert(t, u);
        }
        u
    }

    /// `t` with `f` of each of its parts, given the binders around that.
    fn map(
        &mut self,
        inner: &mut Inner,
        t: Tm,
        f: &mut dyn FnMut(&mut Self, &mut Inner, Tm) -> Tm,
    ) -> Tm {
        let mut parts: Vec<(Tm, bool)> = vec![];
        let Ok(_) = map_children(self.st, t, &mut |_, part, under| {
            parts.push((part, under));
            Ok::<_, std::convert::Infallible>(part)
        });
        // the first part of a binder is its type
        let domain = parts.first().map(|(part, _)| *part);
        let mut new = vec![];
        for (part, under) in parts {
            if under {
                inner.extend(domain);
            }
            new.push(f(self, inner, part));
            if under {
                inner.pop();
            }
        }
        let mut new = new.into_iter();
        let Ok(t) = map_children(self.st, t, &mut |_, part, _| {
            Ok::<_, std::convert::Infallible>(new.next().unwrap_or(part))
        });
        t
    }

    /// The field `f` of a value of the struct `s`, under a binder for the
    /// value.
    fn projection(&mut self, l: &Context, s: Shape, f: Sym) -> Option<Tm> {
        if let Some(known) = self.fields.projections.get(&(s, f)) {
            return *known;
        }
        let read = self.read_projection(l, s, f);
        self.fields.projections.insert((s, f), read);
        read
    }

    fn read_projection(&mut self, l: &Context, s: Shape, f: Sym) -> Option<Tm> {
        if !self.st.info(s.0).closed() {
            return None;
        }
        let (ty, value) = (mk::shape_ty(self.st, s), mk::bound(self.st, 0));
        let field = self.st.tm(View::Field { t: value, f });
        let read = mk::lam(self.st, ty, field);
        let read = self.k.lowered(self.st, l, read)?;
        let View::Lam { body, .. } = self.st.tm_view(read) else {
            return None;
        };
        self.record(l, s);
        Some(self.settle(body))
    }

    /// The value of the struct `s` as a function of its fields.
    fn pairs(&mut self, l: &Context, s: Shape) -> Option<Tm> {
        if let Some(known) = self.fields.pairs.get(&s) {
            return *known;
        }
        let made = self.made_of(l, s);
        self.fields.pairs.insert(s, made);
        made
    }

    fn made_of(&mut self, l: &Context, s: Shape) -> Option<Tm> {
        if !self.st.info(s.0).closed() {
            return None;
        }
        // the type of a field is under the fields before it, as the domain
        // of a parameter is under the parameters before it
        let fields = self.fields_of(s)?;
        let n = fields.len() as u32;
        let values: Vec<Tm> = (0..n).rev().map(|i| mk::bound(self.st, i)).collect();
        let values = self.st.tms(&values);
        let mut made = self.st.tm(View::Record { s, values });
        for (_, of) in fields.into_iter().rev() {
            let ty = mk::shape_ty(self.st, of);
            made = mk::lam(self.st, ty, made);
        }
        self.record(l, s);
        self.k.lowered(self.st, l, made)
    }

    /// Record which struct has the type of `s` in the kernel: was it new?
    fn record(&mut self, l: &Context, s: Shape) -> bool {
        if !self.st.info(s.0).closed() || self.fields.recorded.insert(s, ()).is_some() {
            return false;
        }
        let ty = mk::shape_ty(self.st, s);
        let ty = self.k.lowered(self.st, l, ty);
        if let Some([first, rest]) = ty.and_then(|ty| args_of(self.st, ty, "PSigma")) {
            let of = self.fields.structs.entry((first, rest));
            let of = of.or_insert(Some(s));
            if *of != Some(s) {
                *of = None;
            }
        }
        true
    }

    /// Record the structs that the variables of `l` hold.
    fn record_known(&mut self, l: &Context) {
        let all = l.iter().chain(self.outer.iter());
        let mut held: Vec<Shape> = all.filter_map(|(_, ty)| shape_in(self.st, ty)).collect();
        while let Some(s) = held.pop() {
            if let Some(fields) = self.fields_of(s)
                && self.record(l, s)
            {
                held.extend((0..fields.len()).filter_map(|i| self.field_shape(&fields, i)));
            }
        }
    }

    /// The struct that `t` is a value of, where the term says it.
    fn struct_of(&mut self, l: &Context, inner: &mut Inner, t: Tm) -> Option<Shape> {
        let s = match self.st.tm_view(t) {
            View::Var { x } => {
                let x = self.st.name(x);
                let mut all = l.iter().rev().chain(self.outer.iter().rev());
                let (_, ty) = all.find(|(y, _)| x == y)?;
                shape_in(self.st, ty)
            }
            View::Bound { i } => {
                let at = inner.len().checked_sub(i as usize + 1)?;
                let s = self.shape_named(inner[at])?;
                Some(shift_shape(self.st, s, i + 1))
            }
            View::Field { t, f } => {
                let s = self.struct_of(l, inner, t)?;
                let fields = self.fields_of(s)?;
                let i = fields.iter().position(|(g, _)| *g == f)?;
                self.field_shape(&fields, i)
            }
            View::SetField { t, .. } => self.struct_of(l, inner, t),
            View::Record { s, .. } => Some(s),
            View::Model { r, .. } => self.shape_named(r),
            View::Cases { r, .. } => match self.st.tm_view(r) {
                View::Lam { body, .. } => {
                    let s = self.shape_named(body)?;
                    unshift_shape(self.st, s, 1)
                }
                _ => None,
            },
            View::LetE { ty, body, .. } => {
                inner.push(ty);
                let s = self.struct_of(l, inner, body);
                inner.pop();
                unshift_shape(self.st, s?, 1)
            }
            _ => None,
        }?;
        matches!(self.st.shape_view(s), ShapeView::Record { .. }).then_some(s)
    }

    fn shape_named(&self, ty: Tm) -> Option<Shape> {
        match self.st.tm_view(ty) {
            View::ShapeTy { s } => Some(s),
            _ => None,
        }
    }

    fn fields_of(&self, s: Shape) -> Option<Vec<(Sym, Shape)>> {
        match self.st.shape_view(s) {
            ShapeView::Record { fields, .. } => Some(self.st.parts_items(fields)),
            _ => None,
        }
    }

    /// The shape of field `i`, outside the binders of the fields before it.
    fn field_shape(&mut self, fields: &[(Sym, Shape)], i: usize) -> Option<Shape> {
        let s = fields[i].1;
        if shape_bound_below(self.st, s, i as u32, 0) {
            return None;
        }
        let s = unshift_shape(self.st, s, i as u32)?;
        match self.st.shape_view(s) {
            ShapeView::Scalar { r#type } => Some(self.shape_named(r#type).unwrap_or(s)),
            _ => Some(s),
        }
    }

    /// `t`, a term in `l`, with each struct that the kernel has in it written
    /// by its name.
    pub fn named(&mut self, l: &Context, t: Tm) -> Tm {
        self.named_in(l, &mut vec![], t, &mut FxMap::default())
    }

    fn named_in(&mut self, l: &Context, inner: &mut Inner, t: Tm, done: &mut FxMap<Tm, Tm>) -> Tm {
        let is = |st: &Store, id: Id| {
            let is = |which| is_of_pairs(st, id.into(), which);
            c::terms::is_tm(st, id) && (is(FIRST) || is(PAIR))
        };
        if !within(self.st, t.0, &mut self.fields.projected, &is) {
            return t;
        }
        if let Some(u) = done.get(&t) {
            return *u;
        }
        let read = self.field_read(l, inner, t, done);
        let u = match read.or_else(|| self.struct_made(l, inner, t, done)) {
            Some(named) => named,
            None => self.map(inner, t, &mut |logic, inner, part| {
                logic.named_in(l, inner, part, done)
            }),
        };
        if closed(self.st, t) {
            done.insert(t, u);
        }
        u
    }

    /// The field that the projection `t` is.
    fn field_read(
        &mut self,
        l: &Context,
        inner: &mut Inner,
        t: Tm,
        done: &mut FxMap<Tm, Tm>,
    ) -> Option<Tm> {
        // field `i` is the first of what is left after `i` others
        let [mut first, mut rest, mut of] = of_pairs(self.st, t, FIRST)?;
        let mut i = 0;
        while let Some(outer) = of_pairs(self.st, of, SECOND) {
            [first, rest, of] = outer;
            i += 1;
        }
        let value = self.named_in(l, inner, of, done);
        if let Some(s) = self.struct_of(l, inner, value) {
            let f = self.fields_of(s)?.get(i)?.0;
            return Some(match self.st.tm_view(value) {
                View::LetE { ty, value, body } => {
                    let body = self.st.tm(View::Field { t: body, f });
                    mk::let_e(self.st, ty, value, body)
                }
                _ => self.st.tm(View::Field { t: value, f }),
            });
        }
        let s = self.struct_at(l, first, rest)?;
        let f = self.fields_of(s)?.get(i)?.0;
        let (ty, v) = (mk::shape_ty(self.st, s), mk::bound(self.st, 0));
        let body = self.st.tm(View::Field { t: v, f });
        Some(mk::let_e(self.st, ty, value, body))
    }

    /// The struct whose type in the kernel is the pair of `first` and `rest`.
    fn struct_at(&mut self, l: &Context, first: Tm, rest: Tm) -> Option<Shape> {
        if !self.fields.structs.contains_key(&(first, rest)) {
            self.record_known(l);
        }
        *self.fields.structs.get(&(first, rest))?
    }

    /// The struct that the pairs `t` are, written out by its fields.
    fn struct_made(
        &mut self,
        l: &Context,
        inner: &mut Inner,
        t: Tm,
        done: &mut FxMap<Tm, Tm>,
    ) -> Option<Tm> {
        let [first, rest, mut value, mut others] = of_pairs(self.st, t, PAIR)?;
        let s = self.struct_at(l, first, rest)?;
        let n = self.fields_of(s)?.len();
        let mut values = vec![self.named_in(l, inner, value, done)];
        while values.len() < n {
            [_, _, value, others] = of_pairs(self.st, others, PAIR)?;
            values.push(self.named_in(l, inner, value, done));
        }
        let values = self.st.tms(&values);
        Some(self.st.tm(View::Record { s, values }))
    }
}

/// The struct that a value of the type `ty` is, where the type names it.
fn shape_in(st: &Store, ty: &c::LogicalTy) -> Option<Shape> {
    match ty {
        c::LogicalTy::Ty { r#type } => match st.tm_view(*r#type) {
            View::ShapeTy { s } => Some(s),
            _ => None,
        },
        c::LogicalTy::Defined { r#type, .. } => shape_in(st, r#type),
        ty => ty.shape(),
    }
}
