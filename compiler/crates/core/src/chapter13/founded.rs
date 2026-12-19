//! Termination of implementations by their form (RFC 0044:
//! `core.check.impl.founded`, `core.check.impl.founded.assoc`) and finite
//! types (RFC 0045: `types.decl.finite`), once per program. The model is
//! `Program.foundedOk` and `Program.finiteOk` (`CoreSpec.Kernel`).

use std::collections::HashMap;

use super::error::{CoreError, Rule};
use super::kernel::ty_params_in;
use crate::chapter13::{Program, Ty};
use proverb_store::terms::Store;

type Chk<T> = Result<T, CoreError>;

/// What sizes read: the store a logical type's term is in, and the
/// implementation's type parameters, which a logical type names through
/// their snapshot, model and model function variables.
struct Sizes<'a> {
    st: &'a Store,
    vars: &'a [String],
}

impl Sizes<'_> {
    /// Each name and type parameter written in a type, each occurrence
    /// counted. A logical type counts the constants and the type parameters
    /// its term names, each occurrence counted; its logical variables count
    /// nothing.
    fn size(&self, t: &Ty) -> usize {
        match t {
            Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
                1 + self.size(t)
            }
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

fn names_assoc(t: &Ty) -> bool {
    match t {
        Ty::Assoc { .. } => true,
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => names_assoc(t),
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
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            assoc_goals(t, out)
        }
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

/// `core.check.impl.founded` and `core.check.impl.founded.assoc`, per
/// implementation.
pub fn founded_ok(st: &Store, p: &Program) -> Chk<()> {
    for i in &p.impls {
        let vars: Vec<String> = i.type_params.iter().map(|q| q.name.clone()).collect();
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
        let in_head = sz.params(&head);
        for q in &i.type_params {
            for b in &q.bounds {
                let goal: Vec<Ty> = std::iter::once(Ty::Param {
                    name: q.name.clone(),
                })
                .chain(b.args.iter().cloned())
                .collect();
                let shown = format!("{}: {}", q.name, b.r#trait);
                if b.args.iter().any(names_assoc) {
                    return bad(
                        Rule::CheckImplFounded,
                        format!("the bound {shown} names an associated type"),
                    );
                }
                if !sz.params(&goal).iter().all(|a| in_head.contains(a)) {
                    return bad(
                        Rule::CheckImplFounded,
                        format!("the bound {shown} names a parameter not in its type or arguments"),
                    );
                }
                if !sz.below(&goal, &head) {
                    return bad(
                        Rule::CheckImplFounded,
                        format!("the bound {shown} is not below the implemented type"),
                    );
                }
                // a binding `N = U` names no associated type, and only
                // parameters of the head
                for (n, u) in &b.bindings {
                    if names_assoc(u) {
                        return bad(
                            Rule::CheckImplFounded,
                            format!("the binding {n} of {shown} names an associated type"),
                        );
                    }
                    if !sz
                        .params(std::slice::from_ref(u))
                        .iter()
                        .all(|a| in_head.contains(a))
                    {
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
                if g.iter().any(names_assoc) {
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
    let looping = on_cycle(&edges);
    match decls.iter().enumerate().find(|(i, _)| looping[*i]) {
        Some((_, (n, _, _))) => Err(CoreError::new(
            Rule::TypesDeclFinite,
            format!("{n} holds a value of its own type inline"),
        )
        .in_decl(n)),
        None => Ok(()),
    }
}

/// Which nodes lie on a cycle: in a strongly connected component of more
/// than one node, or with an edge to themselves (Tarjan, iterative).
fn on_cycle(edges: &[Vec<usize>]) -> Vec<bool> {
    const NONE: usize = usize::MAX;
    let n = edges.len();
    let (mut index, mut low) = (vec![NONE; n], vec![0; n]);
    let (mut on_stack, mut stack) = (vec![false; n], Vec::new());
    let mut out = vec![false; n];
    let mut next = 0;
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        let mut frames = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut k)) = frames.last_mut() {
            if let Some(&w) = edges[v].get(*k) {
                *k += 1;
                out[v] |= w == v;
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(u, _)) = frames.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                let mut component = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on_stack[w] = false;
                    component.push(w);
                    if w == v {
                        break;
                    }
                }
                if component.len() > 1 {
                    component.into_iter().for_each(|w| out[w] = true);
                }
            }
        }
    }
    out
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
