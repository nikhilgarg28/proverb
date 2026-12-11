//! The proofs a logic fn's body leaves to elaboration (`elab.hole`): a
//! call of a logic fn with `needs` whose proof is not written. Lowering
//! puts each as `let h : P := ?i in h`, the proposition `P` written where
//! the hole stands; the walk here opens every binder of the definition as
//! a named local, so the facts in scope at the hole (the fn's own
//! `needs`, the conditions of the `if`s around it) are a context the
//! search reads, and writes the proof found in place of the `let`.

use super::search;
use proverb_core::chapter13 as c;

/// A hole of a logic fn's body: its id and the node that leaves it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Hole {
    pub id: u32,
    pub node: proverb_typed::NodeId,
    /// The fn whose `needs` it proves, for the message.
    pub callee: String,
}

/// `let h : goal := ?id in h`, the form of a hole whose type is `goal`.
pub(super) fn written(goal: c::Tm, id: u32) -> c::Tm {
    c::Tm::LetE {
        ty: Box::new(goal),
        value: Box::new(c::Tm::Hole { id }),
        body: Box::new(c::Tm::Bound { i: 0 }),
    }
}

/// `t` with each index `i` free at binder depth `d` (`i >= d`) replaced
/// by `f(i - d, d)`.
pub(super) fn map_free(t: &c::Tm, d: u32, f: &dyn Fn(u32, u32) -> c::Tm) -> c::Tm {
    let go = |t: &c::Tm| Box::new(map_free(t, d, f));
    let under = |t: &c::Tm| Box::new(map_free(t, d + 1, f));
    let all = |ts: &[c::Tm]| ts.iter().map(|t| map_free(t, d, f)).collect();
    match t {
        c::Tm::Bound { i } if *i >= d => f(i - d, d),
        c::Tm::App { f: g, a } => c::Tm::App { f: go(g), a: go(a) },
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: go(domain),
            body: under(body),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: go(domain),
            body: under(body),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: go(ty),
            value: go(value),
            body: under(body),
        },
        c::Tm::Field { t, f: n } => c::Tm::Field {
            t: go(t),
            f: n.clone(),
        },
        c::Tm::SetField { t, f: n, v } => c::Tm::SetField {
            t: go(t),
            f: n.clone(),
            v: go(v),
        },
        c::Tm::Record { s, values } => c::Tm::Record {
            s: s.clone(),
            values: all(values),
        },
        c::Tm::Variant { s, v, values } => c::Tm::Variant {
            s: s.clone(),
            v: v.clone(),
            values: all(values),
        },
        c::Tm::IsBool { t, value } => c::Tm::IsBool {
            t: go(t),
            value: *value,
        },
        c::Tm::Cases { s, t, r, arms } => c::Tm::Cases {
            s: s.clone(),
            t: go(t),
            r: go(r),
            arms: all(arms),
        },
        c::Tm::Model { t, r } => c::Tm::Model { t: go(t), r: go(r) },
        _ => t.clone(),
    }
}

/// `t` with its variables replaced by `s`'s terms, each moved under the
/// binders it lands beneath (terms may have loose binders).
pub(super) fn subst_under(t: &c::Tm, s: &[(String, c::Tm)]) -> c::Tm {
    fn go(t: &c::Tm, s: &[(String, c::Tm)], d: u32) -> c::Tm {
        let b = |u: &c::Tm| Box::new(go(u, s, d));
        let u = |v: &c::Tm| Box::new(go(v, s, d + 1));
        match t {
            c::Tm::Var { x } => match s.iter().find(|(y, _)| y == x) {
                Some((_, v)) => shift(v, d),
                None => t.clone(),
            },
            c::Tm::App { f, a } => c::Tm::App { f: b(f), a: b(a) },
            c::Tm::Lam { domain, body } => c::Tm::Lam {
                domain: b(domain),
                body: u(body),
            },
            c::Tm::Pi { domain, body } => c::Tm::Pi {
                domain: b(domain),
                body: u(body),
            },
            c::Tm::LetE { ty, value, body } => c::Tm::LetE {
                ty: b(ty),
                value: b(value),
                body: u(body),
            },
            // The other forms bind nothing themselves.
            _ => {
                let at: Vec<(String, c::Tm)> =
                    s.iter().map(|(x, v)| (x.clone(), shift(v, d))).collect();
                t.subst(&at)
            }
        }
    }
    if s.is_empty() {
        return t.clone();
    }
    go(t, s, 0)
}

/// `t` moved under `by` more binders.
pub(super) fn shift(t: &c::Tm, by: u32) -> c::Tm {
    map_free(t, 0, &|j, d| c::Tm::Bound { i: j + by + d })
}

/// `t`, found under `by` binders, outside them: none where it names one
/// of them.
pub(super) fn unshift(t: &c::Tm, by: u32) -> Option<c::Tm> {
    let inner = std::cell::Cell::new(false);
    let out = map_free(t, 0, &|j, d| {
        if j < by {
            inner.set(true);
        }
        c::Tm::Bound {
            i: j.saturating_sub(by) + d,
        }
    });
    (!inner.get()).then_some(out)
}

/// The body `t` of a binder with its variable replaced by `v`.
pub(super) fn instantiate(t: &c::Tm, v: &c::Tm) -> c::Tm {
    map_free(t, 0, &|j, d| match j {
        0 => shift(v, d),
        j => c::Tm::Bound { i: j - 1 + d },
    })
}

/// Why a hole of a definition is not filled.
pub(super) enum Unfilled {
    /// No fact proves it: the hole's id.
    Unproved(u32),
    /// The walk meets a form it does not look under.
    Form,
}

/// The value `t` of a definition with its holes filled by the search,
/// each proposition read with the binders around it as named locals.
pub(super) fn fill(k: &c::kernel::Kernel<'_>, t: &c::Tm) -> Result<c::Tm, Unfilled> {
    fill_in(k, &[], t)
}

/// [`fill`] in the logical context `l`.
pub(super) fn fill_in(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
) -> Result<c::Tm, Unfilled> {
    Walk {
        k,
        l: l.to_vec(),
        fresh: 0,
        open: vec![t.clone()],
    }
    .term(t)
}

struct Walk<'a, 'p> {
    k: &'a c::kernel::Kernel<'p>,
    l: Vec<(String, c::LogicalTy)>,
    fresh: u32,
    /// The term the walk began at and each binder's body it has opened
    /// on the way to where it stands, its variables named locals: the
    /// `Nat` quotients written there give their facts to a hole
    /// ([`Walk::solve`]).
    open: Vec<c::Tm>,
}

impl Walk<'_, '_> {
    fn term(&mut self, t: &c::Tm) -> Result<c::Tm, Unfilled> {
        let go = |w: &mut Self, t: &c::Tm| w.term(t).map(Box::new);
        Ok(match t {
            c::Tm::LetE { ty, value, body }
                if matches!(**value, c::Tm::Hole { .. })
                    && matches!(**body, c::Tm::Bound { i: 0 }) =>
            {
                let c::Tm::Hole { id } = **value else {
                    unreachable!()
                };
                let goal = self.term(ty)?;
                return self.solve(goal).ok_or(Unfilled::Unproved(id));
            }
            c::Tm::Lam { domain, body } => {
                let domain = self.term(domain)?;
                let body = self.under(&domain, body)?;
                c::Tm::Lam {
                    domain: Box::new(domain),
                    body: Box::new(body),
                }
            }
            c::Tm::Pi { domain, body } => {
                let domain = self.term(domain)?;
                let body = self.under(&domain, body)?;
                c::Tm::Pi {
                    domain: Box::new(domain),
                    body: Box::new(body),
                }
            }
            c::Tm::LetE { ty, value, body } => {
                let ty = self.term(ty)?;
                let value = go(self, value)?;
                let body = self.under(&ty, body)?;
                c::Tm::LetE {
                    ty: Box::new(ty),
                    value,
                    body: Box::new(body),
                }
            }
            c::Tm::App { f, a } => c::Tm::App {
                f: go(self, f)?,
                a: go(self, a)?,
            },
            c::Tm::Field { t, f } => c::Tm::Field {
                t: go(self, t)?,
                f: f.clone(),
            },
            c::Tm::SetField { t, f, v } => c::Tm::SetField {
                t: go(self, t)?,
                f: f.clone(),
                v: go(self, v)?,
            },
            c::Tm::Record { s, values } => c::Tm::Record {
                s: s.clone(),
                values: self.all(values)?,
            },
            c::Tm::Variant { s, v, values } => c::Tm::Variant {
                s: s.clone(),
                v: v.clone(),
                values: self.all(values)?,
            },
            c::Tm::IsBool { t, value } => c::Tm::IsBool {
                t: go(self, t)?,
                value: *value,
            },
            c::Tm::Cases { s, t, r, arms } => c::Tm::Cases {
                s: s.clone(),
                t: go(self, t)?,
                r: go(self, r)?,
                arms: self.all(arms)?,
            },
            c::Tm::Model { t, r } => c::Tm::Model {
                t: go(self, t)?,
                r: go(self, r)?,
            },
            _ => t.clone(),
        })
    }

    /// A proof of `goal` where the walk stands. Each `Nat` quotient `a % m`
    /// or `a / m` written in the term around the hole, of no variable bound
    /// below where the walk stands, gives its facts (`r < m` for a positive
    /// `m`, and `a = q * m + r`) as it does in a body
    /// ([`super::logic::quotients`]): they join the context the search
    /// reads, each bound by a `let` around the proof found.
    fn solve(&mut self, goal: c::Tm) -> Option<c::Tm> {
        let mut pairs = vec![];
        for t in &self.open {
            for q in super::logic::quotients(t) {
                if !pairs.contains(&q) {
                    pairs.push(q);
                }
            }
        }
        let mut facts = vec![];
        for (a, m) in &pairs {
            for (prop, proof) in super::logic::quotient_gives(a, m) {
                let x = format!("$q{}", self.fresh);
                self.fresh += 1;
                facts.push((x, prop, proof));
            }
        }
        let mut l = self.l.clone();
        l.extend(facts.iter().map(|(x, prop, _)| {
            (
                x.clone(),
                c::LogicalTy::Ty {
                    r#type: prop.clone(),
                },
            )
        }));
        let goal = c::LogicalTy::Ty { r#type: goal };
        let mut proof = search::solve(self.k, &l, &goal)?;
        for (x, prop, value) in facts.into_iter().rev() {
            proof = c::Tm::LetE {
                ty: Box::new(prop),
                value: Box::new(value),
                body: Box::new(search::abstract_var(&proof, &x, 0)?),
            };
        }
        Some(proof)
    }

    fn all(&mut self, ts: &[c::Tm]) -> Result<Vec<c::Tm>, Unfilled> {
        ts.iter().map(|t| self.term(t)).collect()
    }

    /// The body of a binder of type `domain`, its variable a named local
    /// while the walk is under it.
    fn under(&mut self, domain: &c::Tm, body: &c::Tm) -> Result<c::Tm, Unfilled> {
        if !body_has_hole(body) {
            return Ok(body.clone());
        }
        let x = format!("$b{}", self.fresh);
        self.fresh += 1;
        let open = instantiate(body, &c::Tm::Var { x: x.clone() });
        self.l.push((
            x.clone(),
            c::LogicalTy::Ty {
                r#type: domain.clone(),
            },
        ));
        self.open.push(open.clone());
        let filled = self.term(&open);
        self.open.pop();
        self.l.pop();
        search::abstract_var(&filled?, &x, 0).ok_or(Unfilled::Form)
    }
}

/// `t` has a hole: the walk opens only the binders above one.
fn body_has_hole(t: &c::Tm) -> bool {
    !t.holes().is_empty()
}

/// The constants `t` names.
pub(super) fn constants(t: &c::Tm) -> std::collections::BTreeSet<&str> {
    let mut out = std::collections::BTreeSet::new();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        match t {
            c::Tm::Const { name, .. } => {
                out.insert(name.as_str());
            }
            c::Tm::App { f, a } => todo.extend([&**f, &**a]),
            c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
                todo.extend([&**domain, &**body])
            }
            c::Tm::LetE { ty, value, body } => todo.extend([&**ty, &**value, &**body]),
            c::Tm::Field { t, .. } | c::Tm::IsBool { t, .. } => todo.push(t),
            c::Tm::SetField { t, v, .. } => todo.extend([&**t, &**v]),
            c::Tm::Record { values, .. } | c::Tm::Variant { values, .. } => todo.extend(values),
            c::Tm::Cases { t, r, arms, .. } => {
                todo.extend([&**t, &**r]);
                todo.extend(arms);
            }
            c::Tm::Model { t, r } => todo.extend([&**t, &**r]),
            _ => {}
        }
    }
    out
}
