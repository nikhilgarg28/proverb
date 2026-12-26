//! Termination of implementations by their form (RFC 0044:
//! `core.check.impl.founded`, `core.check.impl.founded.assoc`) and finite
//! types (RFC 0045: `types.decl.finite`), once per program. The model is
//! `Program.foundedOk` and `Program.finiteOk` (`CoreSpec.Kernel`).

use std::collections::HashMap;

use super::error::{CoreError, Rule};
use super::kernel::{const_params_of, ty_params_in};
use crate::chapter13::{Impl, Program, Ty};
use proverb_store::terms::Store;

type Chk<T> = Result<T, CoreError>;

/// What sizes read: the store a logical type's term is in, and the
/// implementation's type parameters, which a logical type names through
/// their snapshot, model and model function variables.
struct Sizes<'a> {
    st: &'a Store,
    vars: &'a [String],
}

/// The const parameters that types name.
fn const_params(ts: &[Ty]) -> Vec<String> {
    let mut out = vec![];
    ts.iter().for_each(|t| const_params_of(t, &mut out));
    out
}

impl Sizes<'_> {
    /// Each name and type parameter written in a type, each occurrence
    /// counted. A logical type counts the constants and the type parameters
    /// its term names, each occurrence counted; its logical variables count
    /// nothing.
    fn size(&self, t: &Ty) -> usize {
        match t {
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Slice { elem: t }
            | Ty::Array { elem: t, .. } => 1 + self.size(t),
            Ty::Tuple { elems: ts, .. }
            | Ty::Named { args: ts, .. }
            | Ty::Assoc { args: ts, .. } => 1 + ts.iter().map(|t| self.size(t)).sum::<usize>(),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                1 + self.size(ret) + params.iter().map(|t| self.size(t)).sum::<usize>()
            }
            Ty::Logical { .. } => {
                let mut ps = vec![];
                super::kernel::logical_names_in(self.st, self.vars, t, &mut ps) + ps.len()
            }
            Ty::Const { .. } => 0,
            _ => 1,
        }
    }

    fn params(&self, ts: &[Ty]) -> Vec<String> {
        let mut out = vec![];
        ts.iter()
            .for_each(|t| ty_params_in(self.st, self.vars, t, &mut out));
        out
    }

    /// `goal` is smaller (`strict`) or not larger than `head`.
    fn sized_below(&self, strict: bool, goal: &[Ty], head: &[Ty]) -> bool {
        let size = |ts: &[Ty]| ts.iter().map(|t| self.size(t)).sum::<usize>();
        let (g, h) = (size(goal), size(head));
        let (gp, hp) = (self.params(goal), self.params(head));
        let occ = |ps: &[String], a: &str| ps.iter().filter(|p| *p == a).count();
        (if strict { g < h } else { g <= h }) && gp.iter().all(|a| occ(&gp, a) <= occ(&hp, a))
    }

    /// `X, B..` is below `H, A..`: `X` smaller than `H`, or not larger and
    /// the whole goal smaller.
    fn below(&self, goal: &[Ty], head: &[Ty]) -> bool {
        let (Some(x), Some(h)) = (goal.first(), head.first()) else {
            return false;
        };
        let (x, h) = (std::slice::from_ref(x), std::slice::from_ref(h));
        self.sized_below(true, x, h)
            || (self.sized_below(false, x, h) && self.sized_below(true, goal, head))
    }
}

pub(super) fn names_assoc(t: &Ty) -> bool {
    match t {
        Ty::Assoc { .. } => true,
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => names_assoc(t),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } => ts.iter().any(names_assoc),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            names_assoc(ret) || params.iter().any(names_assoc)
        }
        _ => false,
    }
}

/// The goals, receiver first, of the projections a type names, outermost.
fn assoc_goals<'t>(t: &'t Ty, out: &mut Vec<&'t [Ty]>) {
    match t {
        Ty::Assoc { args, .. } => out.push(args),
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => assoc_goals(t, out),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } => {
            ts.iter().for_each(|t| assoc_goals(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            assoc_goals(ret, out);
            params.iter().for_each(|t| assoc_goals(t, out))
        }
        _ => {}
    }
}

/// The type parameters of an implementation that only a binding fixes, `X`
/// in `a: Source<Item = X>`: found in rounds, from those its type and
/// arguments name, each by a bound whose own parameters are known.
pub(super) fn fixed_params(st: &Store, i: &Impl) -> Vec<String> {
    let vars: Vec<String> = i.type_params.iter().map(|q| q.name.clone()).collect();
    if i.type_params
        .iter()
        .all(|q| q.bounds.iter().all(|b| b.bindings.is_empty()))
    {
        return vec![];
    }
    let sz = Sizes { st, vars: &vars };
    let head: Vec<Ty> = std::iter::once(&i.ty).chain(&i.args).cloned().collect();
    let mut known = sz.params(&head);
    let mut fixed = vec![];
    loop {
        let mut round = vec![];
        for q in i.type_params.iter().filter(|q| known.contains(&q.name)) {
            for b in &q.bounds {
                if !sz.params(&b.args).iter().all(|a| known.contains(a)) {
                    continue;
                }
                for (_, u) in &b.bindings {
                    if let Ty::Param { name } = u
                        && !known.contains(name)
                        && !round.contains(name)
                    {
                        round.push(name.clone());
                    }
                }
            }
        }
        if round.is_empty() {
            return fixed;
        }
        known.extend(round.iter().cloned());
        fixed.extend(round);
    }
}

/// `core.check.impl.founded` and `core.check.impl.founded.assoc`, per
/// implementation. A bound that names an associated type, or a parameter
/// that only a binding fixes, may be any size: Core follows the evidence it
/// is given and looks for no implementation.
pub fn founded_ok(st: &Store, p: &Program) -> Chk<()> {
    for i in &p.impls {
        let vars: Vec<String> = i
            .type_params
            .iter()
            .filter(|q| !q.r#const)
            .map(|q| q.name.clone())
            .collect();
        let sz = Sizes { st, vars: &vars };
        // the error is the implementation's first member's, as the trait
        // checks name it (`CoreError.orDecl`)
        let owner = i
            .members
            .first()
            .map_or(i.r#trait.as_str(), |(_, f)| f.as_str());
        let bad = |rule, detail: String| {
            Err(CoreError::new(
                rule,
                format!("the implementation of {}: {detail}", i.r#trait),
            )
            .or_decl(owner))
        };
        let head: Vec<Ty> = std::iter::once(i.ty.clone())
            .chain(i.args.iter().cloned())
            .collect();
        if head.iter().any(names_assoc) {
            return bad(
                Rule::CheckImplFounded,
                "its type or arguments name an associated type".into(),
            );
        }
        let fixed = fixed_params(st, i);
        let mut known = sz.params(&head);
        known.extend(fixed.iter().cloned());
        let const_in_head = const_params(&head);
        let among_known = |ts: &[Ty]| {
            sz.params(ts).iter().all(|a| known.contains(a))
                && const_params(ts).iter().all(|a| const_in_head.contains(a))
        };
        for q in &i.type_params {
            for b in &q.bounds {
                let goal: Vec<Ty> = std::iter::once(Ty::Param {
                    name: q.name.clone(),
                })
                .chain(b.args.iter().cloned())
                .collect();
                let shown = format!("{}: {}", q.name, b.r#trait);
                let named = sz.params(&goal);
                if !among_known(&goal) {
                    return bad(
                        Rule::CheckImplFounded,
                        format!("the bound {shown} names a parameter not in its type or arguments"),
                    );
                }
                let projected =
                    b.args.iter().any(names_assoc) || named.iter().any(|a| fixed.contains(a));
                if !projected && !sz.below(&goal, &head) {
                    return bad(
                        Rule::CheckImplFounded,
                        format!("the bound {shown} is not below the implemented type"),
                    );
                }
                // a binding `N = U` names no associated type, and only
                // parameters of the head or that a binding fixes
                for (n, u) in &b.bindings {
                    if names_assoc(u) {
                        return bad(
                            Rule::CheckImplFounded,
                            format!("the binding {n} of {shown} names an associated type"),
                        );
                    }
                    if !among_known(std::slice::from_ref(u)) {
                        return bad(
                            Rule::CheckImplFounded,
                            format!(
                                "the binding {n} of {shown} names a parameter not in its type or arguments"
                            ),
                        );
                    }
                }
            }
        }
        for (n, t) in &i.assoc_tys {
            let mut goals = vec![];
            assoc_goals(t, &mut goals);
            for g in goals {
                if g.iter().any(names_assoc) || sz.params(g).iter().any(|a| fixed.contains(a)) {
                    return bad(
                        Rule::CheckImplFoundedAssoc,
                        format!("{n} names an associated type of an associated type"),
                    );
                }
                if !sz.below(g, &head) {
                    return bad(
                        Rule::CheckImplFoundedAssoc,
                        format!(
                            "{n} names an associated type of a type not below the implemented type"
                        ),
                    );
                }
            }
        }
    }
    Ok(())
}

/// Which parameters each declaration holds inline, by name.
pub(super) type Held = HashMap<String, Vec<bool>>;

/// What a type holds inline: declarations by name and associated types as
/// `I|N`, then type parameters. An associated type holds every argument
/// inline, whatever its definitions do with them: deliberately
/// conservative, and the same in the Lean model (`Program.finiteOk`), so
/// change both or neither.
fn holds_inline(held: &Held, t: &Ty, nodes: &mut Vec<String>, ps: &mut Vec<String>) {
    match t {
        Ty::Param { name } => ps.push(name.clone()),
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| holds_inline(held, t, nodes, ps)),
        Ty::Array { elem, .. } | Ty::Slice { elem } => holds_inline(held, elem, nodes, ps),
        Ty::Named { name, args, .. } => {
            let Some(hs) = held.get(name.as_str()) else {
                return;
            };
            nodes.push(name.clone());
            for (a, h) in args.iter().zip(hs) {
                if *h {
                    holds_inline(held, a, nodes, ps);
                }
            }
        }
        Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } => {
            nodes.push(format!("{trait}|{name}", trait = r#trait));
            args.iter().for_each(|t| holds_inline(held, t, nodes, ps));
        }
        // A trait value holds its body inline after the witness cell; the
        // body's own binders are not names here.
        Ty::Any { body, .. } => {
            let mut inner = vec![];
            holds_inline(held, body, nodes, &mut inner);
            ps.extend(inner.iter().filter_map(|x| super::any_binder_out(x)));
        }
        _ => {}
    }
}

/// The type parameters a type holds inline (`holdsInline`'s second part).
pub(super) fn inline_params(held: &Held, t: &Ty) -> Vec<String> {
    let (mut nodes, mut ps) = (vec![], vec![]);
    holds_inline(held, t, &mut nodes, &mut ps);
    ps
}

/// A declaration's name, type parameters and the types it holds.
type InlineDecl<'p> = (&'p str, Vec<&'p str>, Vec<&'p Ty>);

fn inline_decls(p: &Program) -> Vec<InlineDecl<'_>> {
    p.structs
        .iter()
        .map(|d| {
            (
                d.name.as_str(),
                d.type_params.iter().map(|q| q.name.as_str()).collect(),
                d.fields.iter().map(|f| &f.1).collect(),
            )
        })
        .chain(p.enums.iter().map(|d| {
            (
                d.name.as_str(),
                d.type_params.iter().map(|q| q.name.as_str()).collect(),
                d.variants.iter().flat_map(|v| v.1.iter()).collect(),
            )
        }))
        .collect()
}

/// For each struct and enum, which of its parameters it holds inline
/// (`types.decl.finite`), to a fixed point (`Program.heldParams`).
pub(super) fn held_params(p: &Program) -> Held {
    held_of(&inline_decls(p))
}

fn held_of(decls: &[InlineDecl<'_>]) -> Held {
    let mut held: Held = decls
        .iter()
        .map(|(n, ps, _)| (n.to_string(), vec![false; ps.len()]))
        .collect();
    loop {
        let mut changed = false;
        for (n, ps, ts) in decls {
            let (mut nodes, mut inline) = (vec![], vec![]);
            ts.iter()
                .for_each(|t| holds_inline(&held, t, &mut nodes, &mut inline));
            let own = held.get_mut(*n).expect("every declaration");
            for (h, q) in own.iter_mut().zip(ps) {
                if !*h && inline.iter().any(|a| a == q) {
                    *h = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    held
}

/// The structs and enums a type mentions, in every position.
fn mentioned<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
    match t {
        Ty::Named { name, args, .. } => {
            out.push(name);
            args.iter().for_each(|t| mentioned(t, out));
        }
        Ty::Tuple { elems: args, .. } | Ty::Assoc { args, .. } => {
            args.iter().for_each(|t| mentioned(t, out));
        }
        Ty::Array { elem: t, .. }
        | Ty::Slice { elem: t }
        | Ty::Ptr { target: t }
        | Ty::Static { target: t } => {
            mentioned(t, out);
        }
        Ty::Any { body, .. } => mentioned(body, out),
        _ => {}
    }
}

/// The structs and enums whose values a value of the type holds, in its
/// fields' types as they are written: not what a pointer points at
/// (`heldBy`).
pub fn held_by<'t>(t: &'t Ty, out: &mut Vec<&'t str>) {
    match t {
        Ty::Named { name, args, .. } => {
            out.push(name);
            args.iter().for_each(|t| held_by(t, out));
        }
        Ty::Tuple { elems, .. } => elems.iter().for_each(|t| held_by(t, out)),
        Ty::Array { elem, .. } | Ty::Slice { elem } => held_by(elem, out),
        _ => {}
    }
}

/// Whether a value of the type holds one of an associated type, whose
/// struct or enum the type as it is written does not name
/// (`holdsProjection`).
fn holds_projection(t: &Ty) -> bool {
    match t {
        Ty::Assoc { .. } => true,
        Ty::Named { args: ts, .. } | Ty::Tuple { elems: ts, .. } => ts.iter().any(holds_projection),
        Ty::Array { elem, .. } | Ty::Slice { elem } => holds_projection(elem),
        _ => false,
    }
}

/// Whether `found` holds of the type of a field of the struct or enum
/// `name`, or of one of a declaration that these fields name, themselves or
/// through its own. `names` says what a field's type names
/// (`Program.reached`).
fn reaches<'p>(
    p: &'p Program,
    name: &'p str,
    names: impl Fn(&'p Ty, &mut Vec<&'p str>),
    found: impl Fn(&'p Ty) -> bool,
) -> bool {
    let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
    let mut next = vec![name];
    while let Some(n) = next.pop() {
        let fields: Vec<&Ty> = if let Some(d) = p.structs.iter().find(|d| d.name == n) {
            d.fields.iter().map(|f| &f.1).collect()
        } else if let Some(d) = p.enums.iter().find(|d| d.name == n) {
            d.variants.iter().flat_map(|v| &v.1).collect()
        } else {
            vec![]
        };
        if fields.iter().any(|t| found(t)) {
            return true;
        }
        let mut here = vec![];
        fields.into_iter().for_each(|t| names(t, &mut here));
        next.extend(here.into_iter().filter(|n| seen.insert(n)));
    }
    false
}

/// Whether the fields of the struct or enum `name` mention it, themselves
/// or through the fields of the declarations they mention
/// (`Program.mentionsItself`).
pub fn mentions_itself(p: &Program, name: &str) -> bool {
    reaches(p, name, mentioned, |t| {
        let mut here = vec![];
        mentioned(t, &mut here);
        here.contains(&name)
    })
}

/// Whether the struct or enum `name` has its own model or may hold a value
/// of a struct that has one (`Program.holdsOwn`).
pub(super) fn declares_own(p: &Program, name: &str) -> bool {
    let own = |n: &str| p.structs.iter().any(|d| d.name == n && d.own.is_some());
    let holds = |t: &'_ Ty| {
        let mut here = vec![];
        held_by(t, &mut here);
        holds_projection(t) || here.into_iter().any(own)
    };
    own(name) || p.structs.iter().any(|d| d.own.is_some()) && reaches(p, name, held_by, holds)
}

/// `types.decl.finite`: no struct or enum holds a value of its own type
/// inline, also through the associated types implementations give. The
/// graph is built once and its cycles found in one pass.
pub fn finite_ok(p: &Program) -> Chk<()> {
    let decls = inline_decls(p);
    let held = held_of(&decls);
    // the definitions of each associated type, by `I|N`
    let mut defs: HashMap<String, Vec<&Ty>> = HashMap::new();
    for i in &p.impls {
        for (m, t) in &i.assoc_tys {
            defs.entry(format!("{}|{m}", i.r#trait))
                .or_default()
                .push(t);
        }
    }
    // nodes: the declarations first, then each associated type met
    let mut names: Vec<String> = decls.iter().map(|d| d.0.to_string()).collect();
    let mut index: HashMap<String, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();
    let mut edges: Vec<Vec<usize>> = Vec::new();
    let mut k = 0;
    while k < names.len() {
        let (mut nodes, mut ps) = (vec![], vec![]);
        let parts: &[&Ty] = match decls.get(k) {
            Some(d) => &d.2,
            None => defs.get(&names[k]).map_or(&[], |v| v.as_slice()),
        };
        parts
            .iter()
            .for_each(|t| holds_inline(&held, t, &mut nodes, &mut ps));
        let mut out: Vec<usize> = nodes
            .into_iter()
            .map(|m| {
                *index.entry(m.clone()).or_insert_with(|| {
                    names.push(m);
                    names.len() - 1
                })
            })
            .collect();
        out.sort_unstable();
        out.dedup();
        edges.push(out);
        k += 1;
    }
    let looping = proverb_work::graph::on_cycle(&edges);
    match decls.iter().enumerate().find(|(i, _)| looping[*i]) {
        Some((_, (n, _, _))) => Err(CoreError::new(
            Rule::TypesDeclFinite,
            format!("{n} holds a value of its own type inline"),
        )
        .in_decl(n)),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn program(v: serde_json::Value) -> Program {
        program_in(&mut crate::chapter13::new_store(), v)
    }

    fn program_in(st: &mut Store, v: serde_json::Value) -> Program {
        let mut base = json!({"definitions": [], "structs": [], "enums": [], "traits": [],
            "impls": [], "fns": [],
            "erasedFns": [], "bodies": []});
        for (k, x) in v.as_object().unwrap() {
            base[k] = x.clone();
        }
        crate::chapter13::terms::with_store(st, || serde_json::from_value(base)).unwrap()
    }

    fn rule(r: Chk<()>) -> &'static str {
        match r {
            Ok(()) => "ok",
            Err(e) => e.rule.id(),
        }
    }

    fn param(n: &str) -> serde_json::Value {
        json!({"param": {"name": n}})
    }
    fn wrap(t: serde_json::Value) -> serde_json::Value {
        json!({"named": {"name": "Wrap", "args": [t], "indices": []}})
    }
    fn assoc(tr: &str, n: &str, t: serde_json::Value) -> serde_json::Value {
        json!({"assoc": {"trait": tr, "name": n, "args": [t], "indices": []}})
    }
    fn imp(
        ty: serde_json::Value,
        tr: &str,
        params: serde_json::Value,
        assocs: serde_json::Value,
    ) -> serde_json::Value {
        json!({"typeParams": params, "ty": ty, "trait": tr, "witness": {"var": {"x": "w"}}, "assocTys": assocs})
    }

    #[test]
    fn termination_by_form() {
        let t = param("T");
        let cases = [
            (
                "bound on a part",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": [{"trait": "Tr", "args": []}]}]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "bound on a fresh parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}, {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "bound on a parameter a binding fixes",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "bound on an associated type through two bindings",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("V")]]}]},
                        {"name": "V", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "ok",
            ),
            (
                "binding to a type over a fresh parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", wrap(param("U"))]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "binding to an associated type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", assoc("Src", "Item", param("T"))]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "associated type of a fixed parameter",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([
                        {"name": "T", "bounds": [{"trait": "Src", "args": [], "bindings": [["Item", param("U")]]}]},
                        {"name": "U", "bounds": [{"trait": "Tr", "args": []}]}
                    ]),
                    json!([["N", assoc("Src", "Item", param("U"))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
            (
                "head names an associated type",
                imp(
                    assoc("Src", "Item", t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([]),
                ),
                "core.check.impl.founded",
            ),
            (
                "associated type of a part",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": [{"trait": "Src", "args": []}]}]),
                    json!([["N", assoc("Src", "Item", t.clone())]]),
                ),
                "ok",
            ),
            (
                "associated type of a larger type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([["N", assoc("Tr", "N", wrap(wrap(t.clone())))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
            (
                "nested associated type",
                imp(
                    wrap(t.clone()),
                    "Tr",
                    json!([{"name": "T", "bounds": []}]),
                    json!([["N", assoc("Tr", "N", assoc("Src", "Item", t.clone()))]]),
                ),
                "core.check.impl.founded.assoc",
            ),
        ];
        for (name, i, want) in cases {
            let p = program(json!({"impls": [i]}));
            assert_eq!(
                rule(founded_ok(&crate::chapter13::new_store(), &p)),
                want,
                "{name}"
            );
        }
    }

    /// A generic logical type names its parameters through their model
    /// variables: `LG T::model` has size 2 and mentions `T`, and
    /// `LG (LG T::model)` has size 3.
    #[test]
    fn logical_heads_name_their_parameters() {
        let lgt = |t: serde_json::Value| json!({"app": {"f": {"const": {"levels": [], "name": "LG"}}, "a": t}});
        let lg = |t: serde_json::Value| json!({"logical": {"ty": {"ty": {"type": lgt(t)}}}});
        let model = |x: &str| json!({"var": {"x": format!("{x}::model")}});
        let bound = |tr: &str, args: serde_json::Value| json!([{"name": "T", "bounds": [{"trait": tr, "args": args}]}]);
        let none = json!([{"name": "T", "bounds": []}]);
        let cases = [
            (
                "bound on the parameter",
                lg(model("T")),
                bound("Tr", json!([])),
                json!([]),
                "ok",
            ),
            (
                "associated type of the parameter",
                lg(model("T")),
                none.clone(),
                json!([["N", assoc("Tr", "N", param("T"))]]),
                "ok",
            ),
            (
                "associated type of a smaller logical type",
                lg(lgt(model("T"))),
                none.clone(),
                json!([["N", assoc("Tr", "N", lg(model("T")))]]),
                "ok",
            ),
            (
                "associated type of the head itself",
                lg(model("T")),
                none.clone(),
                json!([["N", assoc("Tr", "N", lg(model("T")))]]),
                "core.check.impl.founded.assoc",
            ),
            (
                "parameter only as a logical variable",
                lg(json!({"var": {"x": "n"}})),
                bound("Tr", json!([])),
                json!([]),
                "core.check.impl.founded",
            ),
        ];
        for (name, head, params, assocs, want) in cases {
            let mut st = crate::chapter13::new_store();
            let p = program_in(&mut st, json!({"impls": [imp(head, "Tr", params, assocs)]}));
            assert_eq!(rule(founded_ok(&st, &p)), want, "{name}");
        }
    }

    #[test]
    fn finite_types() {
        let named = |n: &str, args: serde_json::Value| json!({"named": {"name": n, "args": args, "indices": []}});
        let u8 = json!({"int": {"width": 8, "signed": false}});
        let chain = |held: serde_json::Value| json!({"name": "Chain", "typeParams": [], "indices": [], "plain": false, "fields": [["next", held]]});
        let pair = json!({"name": "Pair", "typeParams": [{"name": "A", "bounds": []}, {"name": "B", "bounds": []}], "indices": [], "plain": false, "fields": [["a", param("A")], ["b", param("B")]]});
        let boxed = json!({"name": "Boxed", "typeParams": [{"name": "T", "bounds": []}], "indices": [], "plain": false, "fields": [["at", {"ptr": {"target": param("T")}}]]});
        let holder = json!({"name": "Holder", "typeParams": [{"name": "T", "bounds": []}], "indices": [], "plain": false, "fields": [["out", assoc("Shape", "Out", param("T"))]]});
        let shape =
            |out: serde_json::Value| imp(u8.clone(), "Shape", json!([]), json!([["Out", out]]));
        let cases = [
            (
                "holds itself",
                json!({"structs": [chain(named("Chain", json!([])))]}),
                "types.decl.finite",
            ),
            (
                "behind a pointer",
                json!({"structs": [chain(json!({"ptr": {"target": named("Chain", json!([]))}}))]}),
                "ok",
            ),
            (
                "through an argument",
                json!({"structs": [pair, chain(named("Pair", json!([u8, named("Chain", json!([]))])))]}),
                "types.decl.finite",
            ),
            (
                "argument behind a pointer",
                json!({"structs": [boxed, chain(named("Boxed", json!([named("Chain", json!([]))])))]}),
                "ok",
            ),
            (
                "through an associated type",
                json!({"structs": [holder.clone()], "impls": [shape(named("Holder", json!([u8])))]}),
                "types.decl.finite",
            ),
            (
                "associated type elsewhere",
                json!({"structs": [holder], "impls": [shape(u8.clone())]}),
                "ok",
            ),
        ];
        for (name, p, want) in cases {
            assert_eq!(rule(finite_ok(&program(p))), want, "{name}");
        }
    }
}
