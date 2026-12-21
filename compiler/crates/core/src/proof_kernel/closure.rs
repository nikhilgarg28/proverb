//! Per-inductive closure facts of the memory prelude (RFC 0085
//! `logic.store`), as in the Lean model's `closureFacts`. When the kernel
//! admits an inductive type `T` with parameters `p1 .. pn`, it adds up to
//! two facts, `Plain[T]` and `Store[T]`:
//!
//! ```text
//! Plain[T] : forall p1 .. pn, Plain pi -> .. -> Plain (T p1 .. pn)
//! Store[T] : forall p1 .. pn, Store pj -> .. Plain pk -> .. -> Store (T p1 .. pn)
//! ```
//!
//! one hypothesis for each parameter whose type is `Type`. A fact is added
//! only when every constructor field's type is in the class by the
//! prelude's rules: a proposition and `Prop` itself are plain; `Nat`,
//! `Int`, `Bool` and `PUnit` are plain and `Val` storable; a function type
//! is in a class when its argument is plain and its result is in the
//! class; `PSigma A B` when `A` and each `B x` are; a parameter by its
//! hypothesis; `T` itself by the fact being computed; another admitted type
//! by its own fact. The storable fact assumes `Store` of each type
//! parameter, or, when that does not suffice, `Plain` of each one that
//! appears in a function argument. The names hold brackets, so no
//! declaration can take them.

use super::{Context, Id, Kernel, Node, Result, Term};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cls {
    Plain,
    Store,
}

impl Cls {
    fn name(self) -> &'static str {
        match self {
            Cls::Plain => "Plain",
            Cls::Store => "Store",
        }
    }
    /// A hypothesis `self` on a parameter proves the class `c` of it.
    fn gives(self, c: Cls) -> bool {
        self == Cls::Plain || c == Cls::Store
    }
}

/// A fact's hypothesis for each parameter: a class for a type parameter,
/// `None` for any other.
pub(super) type Hyps = Vec<Option<Cls>>;

/// The facts of one admitted type.
#[derive(Clone, Debug, Default)]
pub(super) struct Facts {
    pub(super) plain: Option<Hyps>,
    pub(super) store: Option<Hyps>,
}

impl Facts {
    fn get(&self, c: Cls) -> Option<&Hyps> {
        match c {
            Cls::Plain => self.plain.as_ref(),
            Cls::Store => self.store.as_ref(),
        }
    }
}

/// The name of the fact of class `c` for the type `t`.
pub(super) fn fact_name(c: Cls, t: &str) -> String {
    format!("{}[{t}]", c.name())
}

/// Whether `n` names a closure fact.
pub(super) fn is_fact_name(n: &str) -> bool {
    n.ends_with(']') && (n.starts_with("Plain[") || n.starts_with("Store["))
}

impl Kernel {
    /// The type `t`, under `cx` whose first `params` entries are the
    /// parameters, is in the class `c`.
    fn holds(
        &mut self,
        cx: &mut Context,
        params: usize,
        hyps: &[Option<Cls>],
        this: &str,
        c: Cls,
        t: Id,
    ) -> Result<bool> {
        // a proof: its type is a proposition
        if let Ok(ty) = self.infer(cx, t)
            && let Ok(ty) = self.whnf(cx, ty)
            && matches!(self.node(ty), Node::Sort(0))
        {
            return Ok(true);
        }
        let t = self.whnf(cx, t)?;
        Ok(match self.node(t) {
            Node::Sort(u) => u == 0,
            Node::Bound(i) => {
                let depth = cx.entries.len();
                match depth.checked_sub(1 + i as usize) {
                    Some(p) if p < params => hyps[p].is_some_and(|h| h.gives(c)),
                    _ => false,
                }
            }
            Node::Pi(a, b) => {
                if !self.holds(cx, params, hyps, this, Cls::Plain, a)? {
                    return Ok(false);
                }
                self.bind(cx, a);
                let r = self.holds(cx, params, hyps, this, c, b);
                cx.pop();
                r?
            }
            _ => {
                let (head, args) = self.spine(t);
                let Node::Constant(k, _) = self.node(head) else {
                    return Ok(false);
                };
                let k: &str = &k.text;
                if k == this {
                    true
                } else if k == "Val" {
                    c == Cls::Store
                } else if matches!(k, "Nat" | "Int" | "Bool" | "PUnit") {
                    true
                } else if k == "PSigma" && args.len() == 2 {
                    let (a, b) = (args[0], args[1]);
                    if !self.holds(cx, params, hyps, this, c, a)? {
                        return Ok(false);
                    }
                    self.bind(cx, a);
                    let shifted = self.shift(b, 1, 0)?;
                    let x = self.intern(Node::Bound(0));
                    let bx = self.app(shifted, x);
                    let r = self.holds(cx, params, hyps, this, c, bx);
                    cx.pop();
                    r?
                } else if let Some(hs) = self.closure_facts.get(k).and_then(|f| f.get(c)).cloned() {
                    if hs.len() != args.len() {
                        return Ok(false);
                    }
                    for (h, a) in hs.iter().zip(args) {
                        if let Some(h) = h
                            && !self.holds(cx, params, hyps, this, *h, a)?
                        {
                            return Ok(false);
                        }
                    }
                    true
                } else {
                    false
                }
            }
        })
    }

    /// Compute and add the closure facts of the admitted inductive `name`,
    /// whose parameters' types are `param_types` and constructors' fields
    /// `ctor_fields` (each under the parameters and the fields before it).
    pub(super) fn add_closure_facts(
        &mut self,
        name: &str,
        param_types: &[Term],
        ctor_fields: &[Vec<Term>],
    ) -> Result<()> {
        let n = param_types.len();
        // which parameters are types, and which appear in a function argument
        let mut cx = Context::default();
        let mut is_type = vec![];
        for p in param_types {
            let id = self.input(p)?;
            let w = self.whnf(&mut cx, id)?;
            is_type.push(matches!(self.node(w), Node::Sort(1)));
            self.bind(&mut cx, id);
        }
        let attempt = |k: &mut Kernel, c: Cls, hyps: &Hyps| -> Result<bool> {
            for fs in ctor_fields {
                let mut cx = Context::default();
                for p in param_types {
                    let id = k.input(p)?;
                    k.bind(&mut cx, id);
                }
                for f in fs {
                    let id = k.input(f)?;
                    if !k.holds(&mut cx, n, hyps, name, c, id)? {
                        return Ok(false);
                    }
                    k.bind(&mut cx, id);
                }
            }
            Ok(true)
        };
        let by = |f: &dyn Fn(usize) -> Cls| -> Hyps {
            (0..n).map(|p| is_type[p].then(|| f(p))).collect()
        };
        let plain_hyps = by(&|_| Cls::Plain);
        // read off the declaration (`store_hyps`), so the core can apply it
        let store_hyps: Hyps = store_hyps(param_types, ctor_fields)
            .into_iter()
            .map(|h| h.map(|plain| if plain { Cls::Plain } else { Cls::Store }))
            .collect();
        let plain = attempt(self, Cls::Plain, &plain_hyps)?.then_some(plain_hyps);
        let store = attempt(self, Cls::Store, &store_hyps)?.then_some(store_hyps);
        for (c, hyps) in [(Cls::Plain, &plain), (Cls::Store, &store)] {
            if let Some(h) = hyps {
                let statement = fact_statement(name, param_types, c, h);
                self.fact_types.insert(fact_name(c, name), statement);
            }
        }
        self.closure_facts
            .insert(name.to_string(), Facts { plain, store });
        Ok(())
    }
}

/// `forall ps, hyps -> cls (T ps)`.
fn fact_statement(name: &str, param_types: &[Term], c: Cls, hyps: &Hyps) -> Term {
    use super::inductive::{app, bound, constant, pi};
    let n = param_types.len() as u32;
    let k = hyps.iter().filter(|h| h.is_some()).count() as u32;
    // the type at its parameters, under the parameters then k hypotheses
    let made = (0..n).fold(constant(name, vec![]), |f, i| app(f, bound(k + n - 1 - i)));
    let mut body = app(constant(c.name(), vec![]), made);
    // hypotheses, innermost last: the j-th hypothesis is about parameter p,
    // under the parameters and the j hypotheses before it
    let hs: Vec<(usize, Cls)> = hyps
        .iter()
        .enumerate()
        .filter_map(|(p, h)| h.map(|h| (p, h)))
        .collect();
    for (j, &(p, h)) in hs.iter().enumerate().rev() {
        let param = bound(j as u32 + n - 1 - p as u32);
        body = pi(app(constant(h.name(), vec![]), param), body);
    }
    for p in param_types.iter().rev() {
        body = pi(p.clone(), body);
    }
    body
}

/// `t` mentions the bound variable `x` inside some function argument.
/// The hypotheses of the storable closure fact of an inductive whose
/// parameters' types are `param_types` and constructors' fields
/// `ctor_fields`, for each parameter: none for one that is not a type,
/// `Plain` (`true`) for a type parameter some field takes a function from,
/// `Store` (`false`) for any other. As the Lean model's `storeHyps`, read
/// off the declaration.
pub(crate) fn store_hyps_of(i: &super::Inductive) -> Vec<Option<bool>> {
    // the parameters' types, and each constructor's fields after them
    let n = i.params as usize;
    let mut params = vec![];
    let mut t = &i.r#type;
    while params.len() < n {
        let Term::Pi { domain, body } = t else { break };
        params.push((**domain).clone());
        t = body;
    }
    let fields: Vec<Vec<Term>> = i
        .ctors
        .iter()
        .map(|c| {
            let mut t = &c.r#type;
            for _ in 0..n {
                if let Term::Pi { body, .. } = t {
                    t = body;
                }
            }
            let mut out = vec![];
            while let Term::Pi { domain, body } = t {
                out.push((**domain).clone());
                t = body;
            }
            out
        })
        .collect();
    store_hyps(&params, &fields)
}

fn store_hyps(param_types: &[Term], ctor_fields: &[Vec<Term>]) -> Vec<Option<bool>> {
    let n = param_types.len();
    (0..n)
        .map(|p| {
            matches!(param_types[p], Term::Sort { level: 1 }).then(|| {
                ctor_fields.iter().any(|fs| {
                    fs.iter()
                        .enumerate()
                        .any(|(j, f)| in_domain(f, (j + n - 1 - p) as u32))
                })
            })
        })
        .collect()
}

fn in_domain(t: &Term, x: u32) -> bool {
    match t {
        Term::Pi { domain, body } => mentions(domain, x) || in_domain(body, x + 1),
        Term::App { r#fn, arg } => in_domain(r#fn, x) || in_domain(arg, x),
        Term::Lam { domain, body } => in_domain(domain, x) || in_domain(body, x + 1),
        Term::LetE {
            r#type,
            value,
            body,
        } => in_domain(r#type, x) || in_domain(value, x) || in_domain(body, x + 1),
        _ => false,
    }
}

fn mentions(t: &Term, x: u32) -> bool {
    match t {
        Term::Bound { index } => *index == x,
        Term::Pi { domain, body } | Term::Lam { domain, body } => {
            mentions(domain, x) || mentions(body, x + 1)
        }
        Term::App { r#fn, arg } => mentions(r#fn, x) || mentions(arg, x),
        Term::LetE {
            r#type,
            value,
            body,
        } => mentions(r#type, x) || mentions(value, x) || mentions(body, x + 1),
        _ => false,
    }
}
