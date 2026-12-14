//! Dependent record snapshots (CoreSpec.Kernel.recordType). Proof predicates
//! take preceding data in field order. Both builders produce the same PSigma
//! terms. Sharing matters here because projections occur inside later types.
use super::{Apply, CheckedLogicEnv, Result, Term, c, shift};
use proverb_store::terms::Id;

pub(crate) enum Component {
    Data(Term),
    Family(Term),
    Proof(Term),
}

/// A field type can contain earlier projections under another binder.
pub(crate) trait Build: Apply {
    fn bind(&mut self, ty: Self::Value, body: Self::Value) -> Self::Value;
    fn app(&mut self, f: Self::Value, a: Self::Value) -> Self::Value;
    fn lift(&mut self, t: &Self::Value) -> Result<Self::Value>;
}

impl Build for () {
    fn bind(&mut self, ty: Term, body: Term) -> Term {
        super::lam(ty, body)
    }
    fn app(&mut self, f: Term, a: Term) -> Term {
        super::app(f, a)
    }
    fn lift(&mut self, t: &Term) -> Result<Term> {
        shift(t, 1, 0)
    }
}

impl Build for CheckedLogicEnv {
    fn bind(&mut self, ty: Id, body: Id) -> Id {
        self.lam_here(ty, body)
    }
    fn app(&mut self, f: Id, a: Id) -> Id {
        self.app_here(f, a)
    }
    fn lift(&mut self, t: &Id) -> Result<Id> {
        self.lift_here(*t)
    }
}

impl Component {
    fn levels(&self) -> &'static [u32] {
        match self {
            Self::Data(_) | Self::Family(_) => &[1, 1],
            Self::Proof(_) => &[0, 1],
        }
    }
    fn domain<B: Build>(&self, b: &mut B, depth: u32, data: &[B::Value]) -> Result<B::Value> {
        match self {
            Self::Data(t) => b.apply(shift(t, depth, 0)?, []),
            Self::Proof(p) | Self::Family(p) => {
                let pred = b.apply(shift(p, depth, 0)?, [])?;
                Ok(data.iter().cloned().fold(pred, |f, a| b.app(f, a)))
            }
        }
    }
    fn extend<V>(&self, data: &mut Vec<V>, value: V) {
        if matches!(self, Self::Data(_)) {
            data.push(value);
        }
    }
    fn under<B: Build>(&self, b: &mut B, data: &[B::Value]) -> Result<Vec<B::Value>> {
        let mut next = data.iter().map(|t| b.lift(t)).collect::<Result<Vec<_>>>()?;
        self.extend(&mut next, b.apply(Term::Bound { index: 0 }, [])?);
        Ok(next)
    }
    fn parts<B: Build>(
        &self,
        b: &mut B,
        rest: &[Self],
        tail: &Term,
        data: &[B::Value],
    ) -> Result<(B::Value, B::Value)> {
        let ty = self.domain(b, 0, data)?;
        let next = self.under(b, data)?;
        let body = telescope(b, rest, tail, 1, next)?;
        Ok((ty.clone(), b.bind(ty, body)))
    }
}

fn telescope<B: Build>(
    b: &mut B,
    fields: &[Component],
    tail: &Term,
    mut depth: u32,
    mut data: Vec<B::Value>,
) -> Result<B::Value> {
    let mut domains = Vec::with_capacity(fields.len());
    for f in fields {
        domains.push((f.levels(), f.domain(b, depth, &data)?));
        data = f.under(b, &data)?;
        depth = depth
            .checked_add(1)
            .ok_or("runtime model: binder overflow")?;
    }
    let mut body = b.apply(shift(tail, depth, 0)?, [])?;
    for (levels, ty) in domains.into_iter().rev() {
        let family = b.bind(ty.clone(), body);
        body = b.apply(c("PSigma", levels), [ty, family])?;
    }
    Ok(body)
}

pub(crate) fn ty(fields: &[Component], tail: &Term) -> Result<Term> {
    telescope(&mut (), fields, tail, 0, Vec::new())
}

pub(crate) fn value<B: Build>(
    b: &mut B,
    fields: &[Component],
    tail: &Term,
    values: &[B::Value],
    unit: Term,
) -> Result<B::Value> {
    if fields.len() != values.len() {
        return Err("runtime model: wrong constructor field arity".into());
    }
    let mut data = vec![];
    let mut ctors = Vec::with_capacity(fields.len());
    for (i, (f, v)) in fields.iter().zip(values).enumerate() {
        let (ty, family) = f.parts(b, &fields[i + 1..], tail, &data)?;
        ctors.push(b.apply(c("PSigma.mk", f.levels()), [ty, family, v.clone()])?);
        f.extend(&mut data, v.clone());
    }
    let unit = b.apply(unit, [])?;
    Ok(ctors
        .into_iter()
        .rev()
        .fold(unit, |rest, ctor| b.app(ctor, rest)))
}

pub(crate) fn project<B: Build>(
    b: &mut B,
    fields: &[Component],
    tail: &Term,
    mut value: B::Value,
    index: usize,
) -> Result<B::Value> {
    let mut data = vec![];
    for (i, f) in fields.iter().enumerate() {
        let (ty, family) = f.parts(b, &fields[i + 1..], tail, &data)?;
        let args = [ty, family, value];
        let field = b.apply(c("PSigma.fst", f.levels()), args.clone())?;
        if index == i {
            return Ok(field);
        }
        f.extend(&mut data, field);
        value = b.apply(c("PSigma.snd", f.levels()), args)?;
    }
    Err("runtime model: unknown field".into())
}
