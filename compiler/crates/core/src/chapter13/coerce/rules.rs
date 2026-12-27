//! Instantiate the side conditions of coerce.match at a call. The
//! comparison runs before a proof hole is offered to proof search.
//! Replay reconstructs the same obligations from the types and facts.
use super::{At, Context, Side, Step, Ty, compare};
use crate::chapter13::{
    LogicalTy, Tm,
    context::RProj,
    kernel::{self as k, Inst, Kernel},
    lookup::declared,
    terms::{Terms, View, mk},
};
use proverb_store::terms::Store;

const COERCES: &str = "foundation::mem::coerces";
const TAKES: &str = "foundation::mem::takes";
const RETURNS: &str = "foundation::mem::returns";
const SAME: &str = "foundation::mem::same_parts";

type Scope = [(String, LogicalTy)];

fn prop(t: &LogicalTy) -> Option<Tm> {
    if let LogicalTy::Ty { r#type } = t {
        Some(*r#type)
    } else {
        None
    }
}

fn fact_keys(st: &Store, scope: &Scope, p: Tm) -> Option<(bool, Tm, Tm)> {
    if let Some(args) = mk::args_of::<16>(st, p, COERCES) {
        return Some((false, args[4], args[12]));
    }
    // same_type gives an iff. Only its true arm has the equality.
    let eq = if let Some([forward, _]) = mk::args_of(st, p, "And") {
        let View::Pi { domain, body } = st.tm_view(forward) else {
            return None;
        };
        let [kind, x, truth] = mk::args_of(st, domain, "Eq")?;
        if mk::as_const(st, kind) != Some("Bool")
            || mk::as_const(st, truth) != Some("Bool.true")
            || !scope
                .iter()
                .filter_map(|(_, t)| prop(t))
                .any(|h| matches!(st.tm_view(h),View::IsBool{t,value:true} if t==x) || h == domain)
        {
            return None;
        }
        body
    } else {
        p
    };
    let [kind, a, b] = mk::args_of(st, eq, "Eq")?;
    if mk::as_const(st, kind) != Some("TypeId") {
        return None;
    }
    let key = |t| mk::args_of::<9>(st, t, "foundation::marker::typeid").map(|xs| xs[4]);
    Some((true, key(a)?, key(b)?))
}

#[derive(Default)]
struct Pairs {
    equal: Vec<(Ty, Ty)>,
    known: Vec<(Ty, Ty)>,
}

fn pairs(ctx: &mut At<'_, '_>, scope: &Scope, a: &Ty, b: &Ty) -> Pairs {
    let facts: Vec<_> = scope
        .iter()
        .filter_map(|(_, t)| fact_keys(ctx.store, scope, prop(t)?))
        .collect();
    if facts.is_empty() {
        return Default::default();
    }
    let mut keys = vec![];
    for outer in [a, b] {
        let mut ty = outer.clone();
        loop {
            let key = ctx.kernel.exact(ctx.store, &ty);
            if keys.iter().any(|(_, u)| u == &ty) {
                break;
            }
            keys.push((key, ty.clone()));
            ty = match ty {
                Ty::Array { elem, .. } | Ty::Slice { elem } => *elem,
                _ => match ctx.field(&ty) {
                    Some(f) => f,
                    None => break,
                },
            };
        }
    }
    let find = |t| keys.iter().find(|(k, _)| *k == t).map(|(_, u)| u.clone());
    let (mut equal, mut known) = (vec![], vec![]);
    for (same, left, right) in facts {
        if let (Some(x), Some(y)) = (find(left), find(right)) {
            (if same { &mut equal } else { &mut known }).push((x, y));
        }
    }
    Pairs { equal, known }
}

fn positive_stride(t: &Ty) -> bool {
    match t {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::Ptr { .. } => true,
        Ty::Array {
            elem,
            len: super::Len::Lit { n },
        } => *n > 0 && positive_stride(elem),
        _ => false,
    }
}

struct Rules<'a, 'p> {
    k: &'a Kernel<'p>,
    st: &'a mut Store,
}

impl Rules<'_, '_> {
    fn field(&mut self, t: &Ty) -> Option<(String, Ty, bool)> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let d = declared(&self.k.program.structs, name)?;
        let i = d.coerce_field?;
        let (f, u) = self.k.fields_of_named(self.st, t)?.get(i)?.clone();
        Some((f, u, !d.proofs.is_empty()))
    }

    // Construct the proof-free target snapshot along a chain of
    // projections and constructors. A guard on the target refers to
    // this snapshot, not to the original outer value.
    fn construct(&mut self, t: &Ty, x: Tm, goals: &mut Vec<Tm>) -> Option<Option<Tm>> {
        let Ty::Named { name, .. } = t else {
            return None;
        };
        let d = declared(&self.k.program.structs, name)?;
        let mut values = vec![];
        for (i, (f, ty)) in self.k.fields_of_named(self.st, t)?.into_iter().enumerate() {
            let v = if Some(i) == d.coerce_field {
                x
            } else if d.proofs.contains(&f) {
                let Ty::Logical { ty: ty0, .. } = ty else {
                    return None;
                };
                let inst = Inst::fields(values.iter().map(|(f, v)| (f, *v)));
                goals.push(prop(&self.k.subst(self.st, &inst, &ty0))?);
                continue;
            } else {
                self.k.tuple(self.st, &ty, vec![])
            };
            values.push((f, v));
        }
        Some(
            d.proofs
                .is_empty()
                .then(|| self.k.struct_(self.st, t, &values)),
        )
    }

    fn conditions(
        &mut self,
        kind: &str,
        step: &Step,
        a: &Ty,
        b: &Ty,
        x: Option<Tm>,
        goals: &mut Vec<Tm>,
    ) -> Option<Option<Tm>> {
        let st = &mut *self.st;
        match step {
            Step::Identical => Some(x),
            Step::TypeId => Some(None),
            Step::Fact => (kind == COERCES).then_some(None),
            Step::Field(Side::Source, rest) => {
                let (f, t, guard) = self.field(a)?;
                if guard && kind == RETURNS {
                    return None;
                }
                let part = x.map(|v| self.k.part(self.st, &v, &RProj::Field(f)));
                self.conditions(kind, rest, &t, b, part, goals)
            }
            Step::Field(Side::Target, rest) => {
                let (_, u, guard) = self.field(b)?;
                let v = self.conditions(kind, rest, a, &u, x, goals)?;
                if kind != TAKES {
                    return Some(None);
                }
                if guard && v.is_none() {
                    return None;
                }
                match v {
                    Some(v) => self.construct(b, v, goals),
                    None => Some(None),
                }
            }
            Step::Elements(rest) => {
                let (t, u) = match (a, b) {
                    (Ty::Array { elem: t, .. }, Ty::Array { elem: u, .. })
                    | (Ty::Slice { elem: t }, Ty::Slice { elem: u }) => (t, u),
                    _ => return None,
                };
                self.conditions(kind, rest, t, u, None, goals)?;
                Some(None)
            }
            Step::Group(side, n, rest) => {
                let (outer, flat) = if *side == Side::Source {
                    (a, b)
                } else {
                    (b, a)
                };
                let (leaf, _, elem) = super::group(outer, flat)?;
                let n = k::len_term(st, n);
                if kind == COERCES {
                    let zero = k::nat(st, 0);
                    goals.push(k::nat_lt(st, zero, n));
                    if let (Ty::Array { len: m, .. }, Ty::Array { len: l, .. }) = (outer, flat) {
                        let (m, l) = (k::len_term(st, m), k::len_term(st, l));
                        let size = k::nat_op(st, "Nat.mul", m, n);
                        let nat = mk::c(st, "Nat", &[]);
                        goals.push(k::eq(st, nat, size, l));
                    }
                } else if kind == TAKES && matches!(a, Ty::Slice { .. }) {
                    let count = self.k.count(st, a, &x?);
                    if *side == Side::Target {
                        let rem = k::nat_op(st, "Nat.mod", count, n);
                        let zero = k::nat(st, 0);
                        let nat = mk::c(st, "Nat", &[]);
                        goals.push(k::eq(st, nat, rem, zero));
                    } else if !positive_stride(leaf) {
                        let total = k::nat_op(st, "Nat.mul", count, n);
                        let max = k::nat(st, (1u128 << self.k.usize()) - 1);
                        goals.push(k::nat_le(st, total, max));
                    }
                }
                let (t, u) = if *side == Side::Source {
                    (leaf, elem)
                } else {
                    (elem, leaf)
                };
                self.conditions(kind, rest, t, u, None, goals)?;
                Some(None)
            }
        }
    }
}

pub(in crate::chapter13) fn entry(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    scope: &Scope,
    inst: &Inst,
    want: &LogicalTy,
    mismatch: &mut Option<String>,
) -> Option<LogicalTy> {
    let term = prop(want)?;
    let View::App { f, .. } = st.tm_view(term) else {
        return None;
    };
    let kind = match mk::as_const(st, f)? {
        COERCES => COERCES,
        TAKES => TAKES,
        RETURNS => RETURNS,
        SAME => SAME,
        _ => return None,
    };
    let [(_, a), (_, b)] = inst.types.as_slice() else {
        return None;
    };
    let (_, args) = mk::spine(st, term);
    if args.get(4) != Some(&k.exact(st, a)) || args.get(12) != Some(&k.exact(st, b)) {
        return None;
    }
    // A direct slice type and a substitution into a generic signature
    // can have different dictionary terms. The arguments of these
    // relations are the two exact types and, for takes, the snapshot.
    // Reuse the fact itself, with no unfolding of the four relations.
    if kind != SAME {
        for (_, ty) in scope {
            let Some(fact) = prop(ty) else { continue };
            let View::App { f: head, .. } = st.tm_view(fact) else {
                continue;
            };
            if head != f {
                continue;
            }
            let (_, given) = mk::spine(st, fact);
            if given.len() == args.len()
                && args[4] == given[4]
                && args[12] == given[12]
                && (kind != TAKES || k.same(st, scope, args.get(16)?, given.get(16)?))
            {
                return Some(ty.clone());
            }
        }
    }
    let mut ctx = At {
        kernel: k,
        store: st,
        module,
        equal: &[],
        known: &[],
    };
    let Pairs { equal, known } = pairs(&mut ctx, scope, a, b);
    let mut ctx = At {
        kernel: k,
        store: st,
        module,
        equal: &equal,
        known: &known,
    };
    let step = match compare(&mut ctx, a, b) {
        Ok(step) => step,
        Err(pair) => {
            if kind == COERCES {
                let (x, y) = *pair;
                let x = crate::chapter13::print::ty(st, &x);
                let y = crate::chapter13::print::ty(st, &y);
                *mismatch = Some(format!("the inner types `{x}` and `{y}` do not match"));
            }
            return None;
        }
    };
    let mut goals = vec![];
    if kind == SAME {
        if matches!(a, Ty::Slice { .. }) && matches!(step, Step::Elements(_)) {
            let (lhs, rhs) = (k.count(st, a, args.get(16)?), k.count(st, b, args.get(17)?));
            let nat = mk::c(st, "Nat", &[]);
            goals.push(k::eq(st, nat, rhs, lhs));
            goals.push(term);
        } else {
            return None;
        }
    } else {
        let x = args.get(16).copied();
        Rules { k, st }.conditions(kind, &step, a, b, x, &mut goals)?;
    }
    let ty = goals
        .into_iter()
        .rev()
        .reduce(|tail, x| k::and_prop(st, x, tail))
        .unwrap_or_else(|| mk::c(st, "True", &[]));
    Some(LogicalTy::Ty { r#type: ty })
}
