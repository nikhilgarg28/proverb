//! The proofs a logic fn's body leaves to elaboration (`elab.hole`): a
//! call of a logic fn with `needs` whose proof is not written. Lowering
//! puts each as `let h : P := ?i in h`, the proposition `P` written where
//! the hole stands; the walk here opens every binder of the definition as
//! a named local, so the facts in scope at the hole (the fn's own
//! `needs`, the conditions of the `if`s around it) are a context the
//! search reads, and writes the proof found in place of the `let`.

use super::search;
use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::Why;
use proverb_core::proof_kernel::{Term, WRONG_ENTRY};
use proverb_store::terms::Store;

// The IDs belong to elaboration. The checker treats them solely as keys
// and checks every returned term. Current values and ordinary holes use
// the first range. A hole that a strategy fills is applied to its request
// (`super::strategy::request`).
pub(super) const LIMIT: u32 = 1 << 30;

/// A written proof met along the rewrites in force (`logic.rewrite.compare`):
/// its hole is filled from that proof alone, which a marker fact names
/// ([`super::search::WRITTEN_FACT`]).
pub(super) fn written_proof(id: u32) -> u32 {
    id | LIMIT
}

pub(super) fn is_written(id: u32) -> bool {
    id >= LIMIT
}

/// A hole of a logic fn's body: its id and the node that leaves it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Hole {
    pub id: u32,
    pub node: proverb_typed::NodeId,
    /// The fn whose `needs` it proves, for the message.
    pub callee: String,
}

/// `let h : goal := hole in h`, the form of a hole whose type is `goal`.
pub(super) fn written(goal: c::TmTree, hole: c::TmTree) -> c::TmTree {
    c::TmTree::LetE {
        ty: Box::new(goal),
        value: Box::new(hole),
        body: Box::new(c::TmTree::Bound { i: 0 }),
    }
}

/// `t` as [`written`] writes it: the hole's id, its goal, and the hole with
/// its request.
pub(super) fn as_written(t: &c::TmTree) -> Option<(u32, &c::TmTree, &c::TmTree)> {
    match t {
        c::TmTree::LetE { ty, value, body } if **body == (c::TmTree::Bound { i: 0 }) => {
            Some((value.hole()?, ty, value))
        }
        _ => None,
    }
}

/// The proofs that the signature of a logic fn leaves to find
/// (`logic.prove.strategy`). Each becomes a definition of its own over
/// what is in scope where it stands, and the signature names that. So a
/// caller reads a signature with its proofs, and they are found once.
pub(super) struct SignatureProofs<'a> {
    pub path: &'a str,
    /// The generic binders, which are variables in a signature.
    pub generic: &'a [(String, c::TmTree)],
    pub found: Vec<SignatureProof>,
}

/// `name : ty := value`, the generic binders still variables in both.
pub(super) struct SignatureProof {
    pub name: String,
    pub ty: c::TmTree,
    pub value: c::TmTree,
    pub hole: Hole,
    /// How many binders it is over besides the generic ones.
    pub arity: usize,
}

const SIGNATURE_PROOF: &str = ".proof";

/// The logic fn whose signature the definition `name` is a proof of, or
/// itself.
pub(super) fn signature_of(name: &str) -> &str {
    match name.rsplit_once(SIGNATURE_PROOF) {
        Some((path, n)) if n.bytes().all(|b| b.is_ascii_digit()) => path,
        _ => name,
    }
}

impl SignatureProofs<'_> {
    /// `t`, a type in the signature under binders of the types `scope`,
    /// with each of its `holes` named, there and in `openings`.
    pub fn name(
        &mut self,
        t: c::TmTree,
        scope: &[c::TmTree],
        holes: &[Hole],
        openings: &mut [super::opening::Opening],
    ) -> c::TmTree {
        if holes.is_empty() {
            return t;
        }
        let mut named = std::collections::BTreeMap::new();
        let mut scope = scope.to_vec();
        let t = self.named(&t, &mut scope, holes, &mut named);
        for o in openings {
            let terms = [&mut o.call, &mut o.body, &mut o.proof].into_iter();
            for t in terms.chain(&mut o.ty) {
                *t = map_written(t, &mut vec![], &mut |id, _, _, _| named.get(&id).cloned());
            }
        }
        t
    }

    fn named(
        &mut self,
        t: &c::TmTree,
        scope: &mut Vec<c::TmTree>,
        holes: &[Hole],
        named: &mut std::collections::BTreeMap<u32, c::TmTree>,
    ) -> c::TmTree {
        map_written(t, scope, &mut |id, goal, hole, scope| {
            if let Some(t) = named.get(&id) {
                return Some(t.clone());
            }
            let of = holes.iter().find(|h| h.id == id)?.clone();
            let goal = self.named(goal, scope, holes, named);
            let name = format!("{}{SIGNATURE_PROOF}{}", self.path, self.found.len());
            let binders = || scope.iter().rev().cloned();
            self.found.push(SignatureProof {
                ty: binders().fold(goal.clone(), |t, d| c::tree::pi(d, t)),
                value: binders().fold(written(goal, hole.clone()), |t, d| c::tree::lam(d, t)),
                name: name.clone(),
                hole: of,
                arity: scope.len(),
            });
            let generic = self.generic.iter().map(|(x, _)| c::tree::var(x));
            let scope = (0..scope.len() as u32).rev();
            let args = generic.chain(scope.map(|i| c::TmTree::Bound { i }));
            let t = c::tree::apps(c::tree::c(&name, &[]), args);
            named.insert(id, t.clone());
            Some(t)
        })
    }
}

/// What [`map_written`] puts for a hole: its id, its goal and the hole with
/// its request, under binders of these types.
type PutFor<'f> =
    dyn FnMut(u32, &c::TmTree, &c::TmTree, &mut Vec<c::TmTree>) -> Option<c::TmTree> + 'f;

/// `t`, under binders of the types `scope`, with what `f` puts for each
/// hole [`written`] there.
fn map_written(t: &c::TmTree, scope: &mut Vec<c::TmTree>, f: &mut PutFor<'_>) -> c::TmTree {
    if let Some((id, goal, hole)) = as_written(t)
        && let Some(t) = f(id, goal, hole, scope)
    {
        return t;
    }
    let mut under = |ty: &c::TmTree, body: &c::TmTree, scope: &mut Vec<c::TmTree>| {
        let ty = map_written(ty, scope, f);
        scope.push(ty.clone());
        let body = map_written(body, scope, f);
        scope.pop();
        (Box::new(ty), Box::new(body))
    };
    match t {
        c::TmTree::App { f: g, a } => c::TmTree::App {
            f: Box::new(map_written(g, scope, f)),
            a: Box::new(map_written(a, scope, f)),
        },
        c::TmTree::Lam { domain, body } => {
            let (domain, body) = under(domain, body, scope);
            c::TmTree::Lam { domain, body }
        }
        c::TmTree::Pi { domain, body } => {
            let (domain, body) = under(domain, body, scope);
            c::TmTree::Pi { domain, body }
        }
        c::TmTree::LetE { ty, value, body } => {
            let (ty, body) = under(ty, body, scope);
            let value = Box::new(map_written(value, scope, f));
            c::TmTree::LetE { ty, value, body }
        }
        c::TmTree::IsBool { t, value } => c::TmTree::IsBool {
            t: Box::new(map_written(t, scope, f)),
            value: *value,
        },
        _ => t.clone(),
    }
}

/// The names of the constants in the requests of `t`'s holes: what their
/// strategies name and run.
pub(super) fn requested(t: &c::TmTree) -> std::collections::BTreeSet<&str> {
    let mut out = std::collections::BTreeSet::new();
    let mut todo = vec![t];
    while let Some(t) = todo.pop() {
        match as_written(t) {
            Some((_, goal, hole)) => {
                out.extend(constants(hole));
                todo.push(goal);
            }
            None => parts(t, &mut todo),
        }
    }
    out
}

/// `hole` under the id `id`, with the same request.
pub(super) fn renumbered(hole: &c::TmTree, id: u32) -> c::TmTree {
    match hole {
        c::TmTree::App { f, a } => c::TmTree::App {
            f: Box::new(renumbered(f, id)),
            a: a.clone(),
        },
        _ => c::TmTree::Hole { id },
    }
}

/// Whether `t`, under `d` of its own binders, names a binder outside it.
/// Reads the term in place and stops at the first one.
pub(super) fn has_loose(t: &c::TmTree, d: u32) -> bool {
    use c::TmTree as T;
    let here = |t: &T| has_loose(t, d);
    match t {
        T::Bound { i } => *i >= d,
        T::ShapeTy { s } => shape_has_loose(s, d),
        T::App { f, a } => here(f) || here(a),
        T::Lam { domain, body } | T::Pi { domain, body } => here(domain) || has_loose(body, d + 1),
        T::LetE { ty, value, body } => here(ty) || here(value) || has_loose(body, d + 1),
        T::Field { t, .. } | T::IsBool { t, .. } => here(t),
        T::SetField { t, v, .. } => here(t) || here(v),
        T::Record { s, values } | T::Variant { s, values, .. } => {
            shape_has_loose(s, d) || values.iter().any(here)
        }
        T::Cases { s, t, r, arms, .. } => {
            shape_has_loose(s, d) || here(t) || here(r) || arms.iter().any(here)
        }
        T::Model { t, r } => here(t) || here(r),
        T::Var { .. }
        | T::Const { .. }
        | T::Nat { .. }
        | T::Sort { .. }
        | T::Unrepresented { .. }
        | T::Hole { .. }
        | T::Now { .. } => false,
    }
}

/// [`has_loose`] of the types in a shape, at the depths [`map_shape`]
/// gives them.
fn shape_has_loose(s: &c::ShapeTree, d: u32) -> bool {
    match s {
        c::ShapeTree::Scalar { r#type: t } | c::ShapeTree::Proof { prop: t } => has_loose(t, d),
        c::ShapeTree::Record { fields, .. } => fields
            .iter()
            .zip(d..)
            .any(|((_, s), d)| shape_has_loose(s, d)),
        c::ShapeTree::Enum { variants, .. } => variants.iter().any(|(_, s)| shape_has_loose(s, d)),
    }
}

/// `t` with each index `i` free at binder depth `d` (`i >= d`) replaced
/// by `f(i - d, d)`.
pub(super) fn map_free(t: &c::TmTree, d: u32, f: &dyn Fn(u32, u32) -> c::TmTree) -> c::TmTree {
    let go = |t: &c::TmTree| Box::new(map_free(t, d, f));
    let under = |t: &c::TmTree| Box::new(map_free(t, d + 1, f));
    let all = |ts: &[c::TmTree]| ts.iter().map(|t| map_free(t, d, f)).collect();
    // a shape's types stand where the shape does, a record's field under
    // a binder for each field before it
    let shape = |s: &c::ShapeTree| {
        map_shape(s, &mut |t: &c::TmTree, k| Some(map_free(t, d + k, f))).expect("a total map")
    };
    match t {
        c::TmTree::ShapeTy { s } => c::TmTree::ShapeTy { s: shape(s) },
        c::TmTree::Bound { i } if *i >= d => f(i - d, d),
        c::TmTree::App { f: g, a } => c::TmTree::App { f: go(g), a: go(a) },
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: go(domain),
            body: under(body),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(domain),
            body: under(body),
        },
        c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
            ty: go(ty),
            value: go(value),
            body: under(body),
        },
        c::TmTree::Field { t, f: n } => c::TmTree::Field {
            t: go(t),
            f: n.clone(),
        },
        c::TmTree::SetField { t, f: n, v } => c::TmTree::SetField {
            t: go(t),
            f: n.clone(),
            v: go(v),
        },
        c::TmTree::Record { s, values } => c::TmTree::Record {
            s: shape(s),
            values: all(values),
        },
        c::TmTree::Variant { s, v, values } => c::TmTree::Variant {
            s: shape(s),
            v: v.clone(),
            values: all(values),
        },
        c::TmTree::IsBool { t, value } => c::TmTree::IsBool {
            t: go(t),
            value: *value,
        },
        c::TmTree::Cases { s, t, r, u, arms } => c::TmTree::Cases {
            s: shape(s),
            t: go(t),
            r: go(r),
            u: *u,
            arms: all(arms),
        },
        c::TmTree::Model { t, r } => c::TmTree::Model { t: go(t), r: go(r) },
        _ => t.clone(),
    }
}

/// A shape with each of its scalar types mapped by `f`, given the number
/// of binders the type is under inside the shape: a record's field is
/// under one for each field before it (`types.logical.snapshot`). None
/// where `f` gives none for one.
pub(super) fn map_shape(
    s: &c::ShapeTree,
    f: &mut dyn FnMut(&c::TmTree, u32) -> Option<c::TmTree>,
) -> Option<c::ShapeTree> {
    fn go(
        s: &c::ShapeTree,
        k: u32,
        f: &mut dyn FnMut(&c::TmTree, u32) -> Option<c::TmTree>,
    ) -> Option<c::ShapeTree> {
        Some(match s {
            c::ShapeTree::Scalar { r#type } => c::ShapeTree::Scalar {
                r#type: Box::new(f(r#type, k)?),
            },
            c::ShapeTree::Proof { prop } => c::ShapeTree::Proof {
                prop: Box::new(f(prop, k)?),
            },
            c::ShapeTree::Record { name, fields } => c::ShapeTree::Record {
                name: name.clone(),
                fields: fields
                    .iter()
                    .enumerate()
                    .map(|(j, (n, s))| Some((n.clone(), go(s, k + j as u32, f)?)))
                    .collect::<Option<_>>()?,
            },
            c::ShapeTree::Enum { name, variants } => c::ShapeTree::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|(n, s)| Some((n.clone(), go(s, k, f)?)))
                    .collect::<Option<_>>()?,
            },
        })
    }
    go(s, 0, f)
}

/// `t` with its variables replaced by `s`'s terms, each moved under the
/// binders it lands beneath (terms may have loose binders).
pub(super) fn subst_under(t: &c::TmTree, s: &[(String, c::TmTree)]) -> c::TmTree {
    fn go(t: &c::TmTree, s: &[(String, c::TmTree)], d: u32) -> c::TmTree {
        let b = |u: &c::TmTree| Box::new(go(u, s, d));
        let u = |v: &c::TmTree| Box::new(go(v, s, d + 1));
        match t {
            c::TmTree::Var { x } => match s.iter().find(|(y, _)| y == x) {
                Some((_, v)) => shift(v, d),
                None => t.clone(),
            },
            c::TmTree::App { f, a } => c::TmTree::App { f: b(f), a: b(a) },
            c::TmTree::Lam { domain, body } => c::TmTree::Lam {
                domain: b(domain),
                body: u(body),
            },
            c::TmTree::Pi { domain, body } => c::TmTree::Pi {
                domain: b(domain),
                body: u(body),
            },
            c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
                ty: b(ty),
                value: b(value),
                body: u(body),
            },
            // The other forms bind nothing themselves.
            _ => {
                let at: Vec<(String, c::TmTree)> =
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
pub(super) fn shift(t: &c::TmTree, by: u32) -> c::TmTree {
    map_free(t, 0, &|j, d| c::TmTree::Bound { i: j + by + d })
}

/// `t`, found under `by` binders, outside them: none where it names one
/// of them.
pub(super) fn unshift(t: &c::TmTree, by: u32) -> Option<c::TmTree> {
    let inner = std::cell::Cell::new(false);
    let out = map_free(t, 0, &|j, d| {
        if j < by {
            inner.set(true);
        }
        c::TmTree::Bound {
            i: j.saturating_sub(by) + d,
        }
    });
    (!inner.get()).then_some(out)
}

/// The body `t` of a binder with its variable replaced by `v`.
pub(super) fn instantiate(t: &c::TmTree, v: &c::TmTree) -> c::TmTree {
    map_free(t, 0, &|j, d| match j {
        0 => shift(v, d),
        j => c::TmTree::Bound { i: j - 1 + d },
    })
}

/// Why a hole of a definition is not filled.
pub(super) enum Unfilled {
    /// No proof of it is found.
    Unproved {
        /// The hole's.
        id: u32,
        /// The context it stands in.
        l: Vec<(String, c::LogicalTy)>,
        /// Why, where there is more to say than that.
        why: Option<Why>,
    },
    /// The walk meets a form it does not look under.
    Form,
}

/// The value `t` of a definition with its holes filled by the search,
/// each proposition read with the binders around it as named locals.
/// `parameters` names the outermost binders, for messages.
pub(super) fn fill(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    t: &c::TmTree,
    parameters: &[String],
) -> Result<c::TmTree, Unfilled> {
    let mut walk = Walk::new(&super::FactSearch, k, st, &[], t);
    walk.parameters = parameters;
    walk.term(t)
}

/// The term `t` with its holes filled in the logical context `l`.
pub(super) fn fill_in(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Result<c::TmTree, Unfilled> {
    fill_with(&super::FactSearch, k, st, l, t)
}

pub(super) fn fill_with(
    search: &search::ProofSearch,
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Result<c::TmTree, Unfilled> {
    Walk::new(search, k, st, l, t).term(t)
}

/// Puts each node of `t` that a hole stands in into `holed`; whether `t`
/// is one.
fn mark(t: &c::TmTree, holed: &mut std::collections::HashSet<*const c::TmTree>) -> bool {
    let mut all = |ts: &[&c::TmTree]| ts.iter().fold(false, |any, t| mark(t, holed) | any);
    let found = match t {
        c::TmTree::App { f, a } => all(&[f, a]),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => all(&[domain, body]),
        c::TmTree::LetE { ty, value, body } => all(&[ty, value, body]),
        c::TmTree::Field { t, .. } | c::TmTree::IsBool { t, .. } => all(&[t]),
        c::TmTree::SetField { t, v, .. } => all(&[t, v]),
        c::TmTree::Model { t, r } => all(&[t, r]),
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
            all(&values.iter().collect::<Vec<_>>());
            !t.holes().is_empty()
        }
        c::TmTree::Cases { t: of, r, arms, .. } => {
            all(&[of, r]);
            all(&arms.iter().collect::<Vec<_>>());
            !t.holes().is_empty()
        }
        _ => !t.holes().is_empty(),
    };
    if found {
        holed.insert(t);
    }
    found
}

/// The walk of a definition's value. It leaves the variables of the binders
/// it is under as indices, so that a binder costs nothing to pass: only what
/// is read at a hole or joins the context is opened ([`Walk::opened`]), and
/// only the proof found is closed.
struct Walk<'a, 'p> {
    search: &'a search::ProofSearch,
    k: &'a c::kernel::Kernel<'p>,
    st: &'a mut Store,
    l: Vec<(String, c::LogicalTy)>,
    fresh: u32,
    /// The law entries of the first entries of `l` ([`super::laws::entries`]),
    /// read when a hole first needs them.
    laws: Vec<Vec<super::laws::Entry>>,
    /// The names in `l` of the binders the walk is under, outermost first.
    names: Vec<String>,
    /// The nodes of the term the walk began at that a hole stands in.
    holed: std::collections::HashSet<*const c::TmTree>,
    /// Whether that term names a `Nat` quotient at all.
    divides: bool,
    /// The `Nat` quotients written in the term the walk began at and in
    /// each binder's body it has opened on the way to where it stands, its
    /// variables named locals: they give their facts to a hole
    /// ([`Walk::solve`]).
    open: Vec<Vec<(c::TmTree, c::TmTree)>>,
    /// The program's names of the binders the walk opens next, while it
    /// is among the parameters of a definition.
    parameters: &'a [String],
    /// Each opened parameter's local and the program's name of it.
    written: Vec<(String, String)>,
}

impl<'a, 'p> Walk<'a, 'p> {
    fn new(
        search: &'a search::ProofSearch,
        k: &'a c::kernel::Kernel<'p>,
        st: &'a mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::TmTree,
    ) -> Self {
        let mut holed = std::collections::HashSet::new();
        mark(t, &mut holed);
        let mut walk = Self {
            search,
            k,
            st,
            l: l.to_vec(),
            fresh: 0,
            laws: vec![],
            names: vec![],
            holed,
            divides: t.any_const(&mut |name| matches!(name, "Nat.mod" | "Nat.div")),
            open: vec![],
            parameters: &[],
            written: vec![],
        };
        walk.read_quotients(t);
        walk
    }

    /// `t`, written under the binders the walk is under, its variables of
    /// them named.
    fn opened(&self, t: &c::TmTree) -> c::TmTree {
        let n = self.names.len();
        map_free(t, 0, &|j, d| match n.checked_sub(j as usize + 1) {
            Some(at) => c::TmTree::Var {
                x: self.names[at].clone(),
            },
            None => c::TmTree::Bound {
                i: j - n as u32 + d,
            },
        })
    }

    /// Reads the quotients of `t`, where the walk stands, for the holes in it.
    fn read_quotients(&mut self, t: &c::TmTree) {
        let found = if self.divides {
            super::logic::quotients(&self.opened(t))
        } else {
            vec![]
        };
        self.open.push(found);
    }

    fn term(&mut self, t: &c::TmTree) -> Result<c::TmTree, Unfilled> {
        if !self.holed.contains(&std::ptr::from_ref(t)) {
            return Ok(t.clone());
        }
        let go = |w: &mut Self, t: &c::TmTree| w.term(t).map(Box::new);
        if let Some((id, goal, hole)) = as_written(t) {
            let goal = self.term(goal)?;
            let (hole, goal) = (self.opened(hole), self.opened(&goal));
            let proof = self
                .solve(id, &hole, goal)
                .map_err(|why| Unfilled::Unproved {
                    id,
                    l: std::mem::take(&mut self.l),
                    why,
                })?;
            return super::binding::under(proof, &self.names).ok_or(Unfilled::Form);
        }
        Ok(match t {
            c::TmTree::Lam { domain, body } => {
                // a binder inside the domain is not a parameter
                let parameters = std::mem::take(&mut self.parameters);
                let domain = self.term(domain)?;
                if let Some((name, rest)) = parameters.split_first() {
                    self.written.push((self.local(), name.clone()));
                    self.parameters = rest;
                }
                let body = self.under(&domain, body)?;
                c::TmTree::Lam {
                    domain: Box::new(domain),
                    body: Box::new(body),
                }
            }
            c::TmTree::Pi { domain, body } => {
                let domain = self.term(domain)?;
                let body = self.under(&domain, body)?;
                c::TmTree::Pi {
                    domain: Box::new(domain),
                    body: Box::new(body),
                }
            }
            c::TmTree::LetE { ty, value, body } => {
                let ty = self.term(ty)?;
                let value = go(self, value)?;
                let body = self.under_let(&ty, &value, body)?;
                c::TmTree::LetE {
                    ty: Box::new(ty),
                    value,
                    body: Box::new(body),
                }
            }
            c::TmTree::App { f, a } => c::TmTree::App {
                f: go(self, f)?,
                a: go(self, a)?,
            },
            c::TmTree::Field { t, f } => c::TmTree::Field {
                t: go(self, t)?,
                f: f.clone(),
            },
            c::TmTree::SetField { t, f, v } => c::TmTree::SetField {
                t: go(self, t)?,
                f: f.clone(),
                v: go(self, v)?,
            },
            c::TmTree::Record { s, values } => c::TmTree::Record {
                s: s.clone(),
                values: self.all(values)?,
            },
            c::TmTree::Variant { s, v, values } => c::TmTree::Variant {
                s: s.clone(),
                v: v.clone(),
                values: self.all(values)?,
            },
            c::TmTree::IsBool { t, value } => c::TmTree::IsBool {
                t: go(self, t)?,
                value: *value,
            },
            c::TmTree::Cases { s, t, r, u, arms } => c::TmTree::Cases {
                s: s.clone(),
                t: go(self, t)?,
                r: go(self, r)?,
                u: *u,
                arms: self.all(arms)?,
            },
            c::TmTree::Model { t, r } => c::TmTree::Model {
                t: go(self, t)?,
                r: go(self, r)?,
            },
            c::TmTree::Now { .. } if !self.names.is_empty() => return Err(Unfilled::Form),
            _ => t.clone(),
        })
    }

    /// A proof of `goal` where the walk stands. Each `Nat` quotient `a % m`
    /// or `a / m` written in the term around the hole, of no variable bound
    /// below where the walk stands, gives its facts (`r < m` for a positive
    /// `m`, and `a = q * m + r`) as it does in a body
    /// ([`super::logic::quotients`]): they join the context the search
    /// reads, each bound by a `let` around the proof found.
    fn solve(
        &mut self,
        id: u32,
        hole: &c::TmTree,
        goal: c::TmTree,
    ) -> Result<c::TmTree, Option<Why>> {
        // `rewrite x => unfold!(f(y));` asks for `x === u` with `u` the body
        // of `x`: true by conversion, so it needs none of the facts below
        if !is_written(id)
            && matches!(hole, c::TmTree::Hole { .. })
            && let Some(("Eq", _, args)) = search::spine(&goal)
            && let [c::TmTree::Sort { u: 0 }, _, _] = args.as_slice()
            && let Some(proof) = search::reflexivity(self.k, self.st, &self.l, &goal)
        {
            return Ok(proof);
        }
        let mut pairs = vec![];
        for q in self.open.iter().flatten() {
            if !pairs.contains(&q) {
                pairs.push(q);
            }
        }
        let mut facts = vec![];
        for (a, m) in pairs {
            for (prop, proof) in super::logic::quotient_gives(a, m) {
                let x = format!("$q{}", self.fresh);
                self.fresh += 1;
                facts.push((x, prop, proof));
            }
        }
        // each law of each relation's dictionary in scope, named
        // (`logic.hole.laws`)
        for (x, a) in &self.l[self.laws.len()..] {
            self.laws.push(super::laws::entries(self.k, self.st, x, a));
        }
        facts.extend(self.laws.iter().flatten().cloned());
        facts.extend(super::laws::concrete_entries(
            self.k, self.st, &self.l, &goal,
        ));
        let mut l = self.l.clone();
        for (x, prop, _) in &facts {
            l.push((x.clone(), search::prop(self.st, prop)));
        }
        let goal = search::prop(self.st, &goal);
        let found = self.search.solution(id, hole, self.k, self.st, &l, &goal);
        found
            .and_then(|proof| super::binding::lets(proof, facts).ok_or(None))
            .map_err(|why| {
                why.or_else(|| {
                    let split = self.search.split_needed(id, self.k, self.st, &l, &goal)?;
                    let advice = search::split_advice(&split, &self.written);
                    Some(Why::Note(advice.into()))
                })
            })
    }

    fn all(&mut self, ts: &[c::TmTree]) -> Result<Vec<c::TmTree>, Unfilled> {
        ts.iter().map(|t| self.term(t)).collect()
    }

    /// The body of a binder of type `domain`, its variable a named local
    /// while the walk is under it.
    fn under(&mut self, domain: &c::TmTree, body: &c::TmTree) -> Result<c::TmTree, Unfilled> {
        if !self.holed.contains(&std::ptr::from_ref(body)) {
            return Ok(body.clone());
        }
        let domain = self.opened(domain);
        let domain = search::prop(self.st, &domain);
        self.open_binder(domain, body)
    }

    /// The body of `let x: ty = value;`, its variable a named local that
    /// keeps its value (`core.ctx`), as Core checks the body.
    fn under_let(
        &mut self,
        ty: &c::TmTree,
        value: &c::TmTree,
        body: &c::TmTree,
    ) -> Result<c::TmTree, Unfilled> {
        if !self.holed.contains(&std::ptr::from_ref(body)) {
            return Ok(body.clone());
        }
        let (ty, value) = (self.opened(ty), self.opened(value));
        let defined = c::LogicalTy::Defined {
            r#type: std::sync::Arc::new(search::prop(self.st, &ty)),
            value: c::tree::id(self.st, &value),
        };
        self.open_binder(defined, body)
    }

    /// The name the next binder's variable gets.
    fn local(&self) -> String {
        format!("$b{}", self.fresh)
    }

    fn open_binder(
        &mut self,
        domain: c::LogicalTy,
        body: &c::TmTree,
    ) -> Result<c::TmTree, Unfilled> {
        let x = self.local();
        self.fresh += 1;
        self.l.push((x.clone(), domain));
        self.names.push(x);
        self.read_quotients(body);
        let filled = self.term(body);
        self.open.pop();
        self.names.pop();
        self.l.pop();
        self.laws.truncate(self.l.len());
        filled
    }
}

/// The `let` in a hole's context `l` whose value does not have the type it
/// states, as the definition writes it. Nothing is proved under such a one.
pub(super) fn misstated(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Option<Term> {
    let (x, why) = k.context_error(st, l)?;
    if !why.ends_with(WRONG_ENTRY) {
        return None;
    }
    let at = l.iter().position(|(y, _)| *y == x)?;
    let c::LogicalTy::Defined { r#type, value } = &l[at].1 else {
        return None;
    };
    let c::LogicalTy::Ty { r#type } = **r#type else {
        return None;
    };
    let names: Vec<String> = l[..at].iter().map(|(y, _)| y.clone()).collect();
    let mut lower = |t| c::kernel::lower_under(st, &names, t).ok().map(Box::new);
    Some(Term::LetE {
        r#type: lower(r#type)?,
        value: lower(*value)?,
        body: Box::new(Term::Bound { index: 0 }),
    })
}

/// A term before its holes are filled, to compare with what it became
/// ([`Pattern::fits`]).
pub(super) struct Pattern(Term);

impl Pattern {
    const ANY: &str = "$any";

    /// `None` for a form the proof checker does not represent.
    pub fn new(t: &c::TmTree) -> Option<Pattern> {
        let any = || c::tree::c(Pattern::ANY, &[]);
        let holes: Vec<_> = t.holes().into_iter().map(|(id, _)| (id, any())).collect();
        // a generic binder is a name here, and abstracted in the definition
        let names = std::cell::RefCell::new(std::collections::BTreeSet::new());
        t.any_var(&|x| {
            names.borrow_mut().insert(x.to_string());
            false
        });
        let names: Vec<_> = names.into_inner().into_iter().map(|x| (x, any())).collect();
        c::tree::lower_closed(&t.fill(&holes).subst(&names))
            .ok()
            .map(Pattern)
    }

    /// Whether `t` is the pattern with its holes filled.
    pub fn fits(&self, t: &Term) -> bool {
        fn go(p: &Term, t: &Term) -> bool {
            let any = |p: &Term| matches!(p, Term::Constant { name, .. } if name == Pattern::ANY);
            match (p, t) {
                _ if any(p) => true,
                (Term::LetE { value, .. }, _) if any(value) => true,
                (Term::App { r#fn: f, arg: a }, Term::App { r#fn: g, arg: b })
                | (Term::Lam { domain: f, body: a }, Term::Lam { domain: g, body: b })
                | (Term::Pi { domain: f, body: a }, Term::Pi { domain: g, body: b }) => {
                    go(f, g) && go(a, b)
                }
                (
                    Term::LetE {
                        r#type: a,
                        value: v,
                        body: e,
                    },
                    Term::LetE {
                        r#type: b,
                        value: w,
                        body: f,
                    },
                ) => go(a, b) && go(v, w) && go(e, f),
                _ => p == t,
            }
        }
        go(&self.0, t)
    }
}

/// The constants `t` names.
pub(super) fn constants(t: &c::TmTree) -> std::collections::BTreeSet<&str> {
    let mut out = std::collections::BTreeSet::new();
    t.any_const(&mut |name| {
        out.insert(name);
        false
    });
    out
}

/// Push the terms directly in `t`. A shape in it is a type, which has no
/// hole.
fn parts<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
    match t {
        c::TmTree::App { f, a } => out.extend([&**f, &**a]),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            out.extend([&**domain, &**body])
        }
        c::TmTree::LetE { ty, value, body } => out.extend([&**ty, &**value, &**body]),
        c::TmTree::Field { t, .. } | c::TmTree::IsBool { t, .. } => out.push(t),
        c::TmTree::SetField { t, v, .. } => out.extend([&**t, &**v]),
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => out.extend(values),
        c::TmTree::Cases { t, r, arms, .. } => {
            out.extend([&**t, &**r]);
            out.extend(arms);
        }
        c::TmTree::Model { t, r } => out.extend([&**t, &**r]),
        _ => {}
    }
}
