//! A single dependency graph for evidence, normalization and class queries.
//! Keeping these in separate analyses would miss cycles through an associated
//! output's fields and the class prerequisites of its implementation.

use super::matching::{self, Pattern};
use super::size_change::{self, Edge, Relation};
use super::substitute::Substitution;
use crate::syntax::*;

#[derive(Clone, PartialEq, Eq)]
enum Operation {
    Evidence(String),
    Normalize(String, String),
    Classes,
    AssociatedClasses(String, String),
}
#[derive(Clone)]
struct Query {
    operation: Operation,
    arguments: Vec<Ty>,
}
struct Node {
    operation: Operation,
    parameters: Vec<TypeParameter>,
    head: Vec<Ty>,
    queries: Vec<Query>,
}
impl Node {
    fn inputs(&self) -> Vec<Ty> {
        self.head
            .iter()
            .cloned()
            .chain(self.parameters.iter().map(|p| Ty::Param(p.name.clone())))
            .collect()
    }
}
fn arguments(a: &TraitApplication) -> Vec<Ty> {
    std::iter::once(a.receiver.clone())
        .chain(a.types.clone())
        .collect()
}
fn evidence(a: &TraitApplication) -> Query {
    Query {
        operation: Operation::Evidence(a.name.clone()),
        arguments: arguments(a),
    }
}
fn class(t: &Ty) -> Query {
    // Class checking an array delegates unconditionally to the element.
    // Contract those known steps before comparing recursive query heads.
    let mut t = t;
    while let Ty::Array(element, _) = t {
        t = element;
    }
    match t {
        Ty::Assoc(n, s, ts, _, m, _) => Query {
            operation: Operation::AssociatedClasses(n.clone(), m.clone()),
            arguments: std::iter::once(*s.clone()).chain(ts.clone()).collect(),
        },
        _ => Query {
            operation: Operation::Classes,
            arguments: vec![t.clone()],
        },
    }
}
fn projections(t: &Ty, out: &mut Vec<Query>) {
    match t {
        Ty::Assoc(n, s, ts, _, m, _) => {
            out.push(Query {
                operation: Operation::Normalize(n.clone(), m.clone()),
                arguments: std::iter::once(*s.clone()).chain(ts.clone()).collect(),
            });
            projections(s, out);
            for t in ts {
                projections(t, out);
            }
        }
        Ty::Apply(_, ts, _) => {
            for t in ts {
                projections(t, out);
            }
        }
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Ref(_, _, t) => projections(t, out),
        Ty::FnPtr(ps, r) => {
            projections(r, out);
            for (_, t) in ps {
                projections(t, out);
            }
        }
        Ty::ExternFn(ps, r) => {
            projections(r, out);
            for t in ps {
                projections(t, out);
            }
        }
        _ => {}
    }
}

pub(super) fn replace_type(t: &Ty, old: &Ty, new: &Ty) -> Ty {
    if t == old {
        return new.clone();
    }
    let f = |t: &Ty| replace_type(t, old, new);
    match t {
        Ty::Apply(n, ts, is) => Ty::Apply(n.clone(), ts.iter().map(f).collect(), is.clone()),
        Ty::Assoc(n, s, ts, is, m, js) => Ty::Assoc(
            n.clone(),
            Box::new(f(s)),
            ts.iter().map(f).collect(),
            is.clone(),
            m.clone(),
            js.clone(),
        ),
        Ty::Ptr(t) => Ty::Ptr(Box::new(f(t))),
        Ty::Array(t, n) => Ty::Array(Box::new(f(t)), *n),
        Ty::Slice(t) => Ty::Slice(Box::new(f(t))),
        Ty::Ref(i, m, t) => Ty::Ref(i.clone(), *m, Box::new(f(t))),
        Ty::FnPtr(ps, r) => Ty::FnPtr(ps.iter().map(|(m, t)| (*m, f(t))).collect(), Box::new(f(r))),
        Ty::ExternFn(ps, r) => Ty::ExternFn(ps.iter().map(f).collect(), Box::new(f(r))),
        _ => t.clone(),
    }
}

fn required_bounds(program: &Program, d: &ImplDecl) -> Vec<TraitApplication> {
    let mut bounds = d.bounds.clone();
    if let Some(t) = program
        .generics
        .traits
        .iter()
        .find(|t| t.name == d.application.name)
    {
        let mut subst = Substitution::default();
        subst
            .types
            .insert("Self".into(), d.application.receiver.clone());
        subst.types.extend(
            t.parameters
                .iter()
                .map(|p| p.name.clone())
                .zip(d.application.types.clone()),
        );
        subst
            .indices
            .extend(t.indices.iter().cloned().zip(d.application.indices.clone()));
        bounds.extend(t.bounds.iter().map(|b| subst.application(b)));
        for a in &t.associated {
            if let Some(value) = d.associated.iter().find(|v| v.name == a.name) {
                let own: Vec<_> = value.indices.iter().cloned().map(Term::Var).collect();
                let projection = Ty::Assoc(
                    t.name.clone(),
                    Box::new(d.application.receiver.clone()),
                    d.application.types.clone(),
                    d.application.indices.clone(),
                    a.name.clone(),
                    own.clone(),
                );
                let mut subst = subst.clone();
                subst.indices.extend(a.indices.iter().cloned().zip(own));
                bounds.extend(a.bounds.iter().map(|b| {
                    let mut b = subst.application(b);
                    b.receiver = replace_type(&b.receiver, &projection, &value.value);
                    b.types = b
                        .types
                        .iter()
                        .map(|t| replace_type(t, &projection, &value.value))
                        .collect();
                    b
                }));
            }
        }
    }
    bounds
}
fn nodes(program: &Program) -> Vec<Node> {
    let mut nodes = vec![];
    for d in &program.generics.impls {
        let bounds = required_bounds(program, d);
        let mut queries: Vec<_> = bounds.iter().map(evidence).collect();
        for t in arguments(&d.application)
            .iter()
            .chain(
                bounds
                    .iter()
                    .flat_map(|b| std::iter::once(&b.receiver).chain(&b.types)),
            )
            .chain(d.equalities.iter().flat_map(|(a, b)| [a, b]))
        {
            projections(t, &mut queries);
        }
        queries.extend(
            d.parameters
                .iter()
                .filter(|p| p.copy || p.discard)
                .map(|p| class(&Ty::Param(p.name.clone()))),
        );
        nodes.push(Node {
            operation: Operation::Evidence(d.application.name.clone()),
            parameters: d.parameters.clone(),
            head: arguments(&d.application),
            queries,
        });
        for a in &d.associated {
            let mut queries = vec![evidence(&d.application)];
            projections(&a.value, &mut queries);
            nodes.push(Node {
                operation: Operation::Normalize(d.application.name.clone(), a.name.clone()),
                parameters: d.parameters.clone(),
                head: arguments(&d.application),
                queries: queries.clone(),
            });
            queries.push(class(&a.value));
            nodes.push(Node {
                operation: Operation::AssociatedClasses(d.application.name.clone(), a.name.clone()),
                parameters: d.parameters.clone(),
                head: arguments(&d.application),
                queries,
            });
        }
    }
    let aggregates = program
        .generics
        .structs
        .iter()
        .map(|d| {
            (
                &d.parameters,
                &d.indices,
                &d.definition.name,
                d.definition
                    .fields
                    .iter()
                    .map(|(_, t)| t)
                    .collect::<Vec<_>>(),
            )
        })
        .chain(program.generics.enums.iter().map(|d| {
            (
                &d.parameters,
                &d.indices,
                &d.definition.name,
                d.definition
                    .variants
                    .iter()
                    .flat_map(|(_, ts)| ts)
                    .collect(),
            )
        }));
    for (parameters, indices, name, fields) in aggregates {
        let mut queries = vec![];
        for t in fields {
            queries.push(class(t));
            projections(t, &mut queries);
        }
        nodes.push(Node {
            operation: Operation::Classes,
            parameters: parameters.clone(),
            head: vec![Ty::Apply(
                name.clone(),
                parameters
                    .iter()
                    .map(|p| Ty::Param(p.name.clone()))
                    .collect(),
                indices.iter().cloned().map(Term::Var).collect(),
            )],
            queries,
        });
    }
    nodes.push(Node {
        operation: Operation::Classes,
        parameters: vec![TypeParameter {
            name: "element".into(),
            copy: false,
            discard: false,
        }],
        head: vec![Ty::Array(Box::new(Ty::Param("element".into())), 0)],
        queries: vec![class(&Ty::Param("element".into()))],
    });
    nodes
}

// Projection outputs are independent unknowns, never the size of their inputs.
// Arrays ignore the length because class recursion only traverses the element.
fn patterns(types: &[Ty], parameters: &[TypeParameter], side: usize) -> Vec<Pattern> {
    fn go(t: &Ty, ps: &[TypeParameter], side: usize, unknown: &mut Vec<Ty>) -> Pattern {
        let children = match t {
            Ty::Apply(n, ts, _) => Some((format!("apply:{n}"), ts.iter().collect::<Vec<_>>())),
            Ty::Array(u, _) => Some(("array".into(), vec![u.as_ref()])),
            Ty::Ptr(u) => Some(("ptr".into(), vec![u.as_ref()])),
            Ty::Slice(u) => Some(("slice".into(), vec![u.as_ref()])),
            _ => None,
        };
        if let Some((n, cs)) = children {
            return Pattern::Constructor(
                n,
                cs.into_iter().map(|t| go(t, ps, side, unknown)).collect(),
            );
        }
        if let Some(p) = matching::pattern(t, ps, side) {
            return p;
        }
        let index = unknown.iter().position(|u| u == t).unwrap_or_else(|| {
            unknown.push(t.clone());
            unknown.len() - 1
        });
        Pattern::Variable(2 * (ps.len() + index) + side)
    }
    let mut unknown = vec![];
    types
        .iter()
        .map(|t| go(t, parameters, side, &mut unknown))
        .collect()
}
fn subterm(part: &Pattern, whole: &Pattern) -> bool {
    match whole {
        Pattern::Variable(_) => false,
        Pattern::Constructor(_, cs) => cs.iter().any(|c| c == part || subterm(part, c)),
    }
}
fn relations(from: usize, to: usize, caller: &[Pattern], callee: &[Pattern]) -> Edge {
    Edge {
        from,
        to,
        matrix: caller
            .iter()
            .flat_map(|a| {
                callee.iter().map(move |b| {
                    if a == b {
                        Relation::Weak
                    } else if subterm(b, a) {
                        Relation::Strict
                    } else {
                        Relation::Unknown
                    }
                })
            })
            .collect(),
    }
}
fn edge(from: usize, to: usize, src: &Node, dst: &Node, query: &Query) -> Option<Edge> {
    if query.operation != dst.operation || query.arguments.len() != dst.head.len() {
        return None;
    }
    let src_inputs = src.inputs();
    let dst_inputs = dst.inputs();
    let sp = patterns(
        &[query.arguments.clone(), src_inputs.clone()].concat(),
        &src.parameters,
        0,
    );
    let tp = patterns(&[dst.head.clone(), dst_inputs].concat(), &dst.parameters, 1);
    let split = query.arguments.len();
    let observed: Vec<_> = sp[split..].iter().chain(&tp[split..]).cloned().collect();
    let solved = matching::solve_observed(
        sp[..split]
            .iter()
            .cloned()
            .zip(tp[..split].iter().cloned())
            .collect(),
        &observed,
    )?;
    Some(relations(
        from,
        to,
        &solved[..src_inputs.len()],
        &solved[src_inputs.len()..],
    ))
}
pub fn check(program: &Program) -> Result<(), String> {
    let super_nodes: Vec<_> = program
        .generics
        .traits
        .iter()
        .map(|t| {
            let parameters: Vec<_> = std::iter::once(TypeParameter {
                name: "Self".into(),
                copy: false,
                discard: false,
            })
            .chain(t.parameters.clone())
            .collect();
            Node {
                operation: Operation::Evidence(t.name.clone()),
                head: parameters
                    .iter()
                    .map(|p| Ty::Param(p.name.clone()))
                    .collect(),
                parameters,
                queries: t.bounds.iter().map(evidence).collect(),
            }
        })
        .collect();
    for (nodes, description) in [
        (super_nodes, "supertrait evidence"),
        (
            nodes(program),
            "bound resolution, class checking or associated normalization",
        ),
    ] {
        let arities: Vec<_> = nodes.iter().map(|n| n.inputs().len()).collect();
        let mut edges = vec![];
        for (i, src) in nodes.iter().enumerate() {
            for q in &src.queries {
                for (j, dst) in nodes.iter().enumerate() {
                    if let Some(e) = edge(i, j, src, dst, q) {
                        edges.push(e);
                    }
                }
            }
        }
        if !size_change::terminates(&arities, &edges) {
            return Err(format!(
                "{description} has a cycle without size-change descent"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn empty() -> Program {
        serde_json::from_str(r#"{"structs":[],"enums":[],"perms":[],"fns":[]}"#).unwrap()
    }
    fn parameter(n: &str) -> TypeParameter {
        TypeParameter {
            name: n.into(),
            copy: false,
            discard: false,
        }
    }
    fn wrap(t: Ty) -> Ty {
        Ty::Apply("Wrap".into(), vec![t], vec![])
    }
    fn application(t: Ty, d: Ty) -> TraitApplication {
        TraitApplication {
            name: "Convert".into(),
            receiver: t,
            types: vec![d],
            indices: vec![],
        }
    }
    fn implementation(
        name: &str,
        head: TraitApplication,
        bounds: Vec<TraitApplication>,
    ) -> ImplDecl {
        ImplDecl {
            logical_witness: None,
            name: name.into(),
            parameters: vec![parameter("T"), parameter("D")],
            indices: vec![],
            application: head,
            bounds,
            equalities: vec![],
            associated: vec![],
            members: vec![],
        }
    }
    #[test]
    fn shrinking_receiver_can_grow_destination_but_not_reset() {
        let t = Ty::Param("T".into());
        let d = Ty::Param("D".into());
        let shrinking = implementation(
            "shrink",
            application(wrap(t.clone()), d.clone()),
            vec![application(t.clone(), wrap(d.clone()))],
        );
        let mut p = empty();
        p.generics.impls.push(shrinking.clone());
        assert!(check(&p).is_ok());
        p.generics.impls[0].bounds = vec![shrinking.application.clone()];
        assert!(check(&p).is_err());
        p.generics.impls[0] = shrinking;
        // A second operation restores the lost wrapper. The local shrink on
        // the first edge cannot establish descent around the complete cycle.
        p.generics.impls[0].bounds[0].name = "Restore".into();
        let mut restore = implementation(
            "restore",
            application(t.clone(), wrap(d.clone())),
            vec![application(wrap(t), d)],
        );
        restore.application.name = "Restore".into();
        p.generics.impls.push(restore);
        assert!(check(&p).is_err());
    }
    #[test]
    fn associated_class_can_reenter_implementation_prerequisites() {
        let mut p = empty();
        p.generics.traits.push(TraitDecl {
            charter: false,
            charter_asset: None,
            logical_interface: None,
            logical_models: vec![],
            logical_self_snapshot: false,
            name: "Family".into(),
            parameters: vec![],
            indices: vec![],
            bounds: vec![],
            associated: vec![AssociatedDecl {
                name: "Out".into(),
                indices: vec![],
                copy: false,
                discard: false,
                bounds: vec![],
            }],
            members: vec![],
        });
        let mut d = implementation(
            "family",
            TraitApplication {
                name: "Family".into(),
                receiver: wrap(Ty::Param("T".into())),
                types: vec![],
                indices: vec![],
            },
            vec![],
        );
        d.parameters = vec![TypeParameter {
            name: "T".into(),
            copy: false,
            discard: true,
        }];
        d.associated = vec![AssociatedDefinition {
            name: "Out".into(),
            indices: vec![],
            value: Ty::Int(32),
        }];
        p.generics.impls.push(d);
        let definition = |name: &str, field| StructDecl {
            representation: crate::syntax::StructRepresentation::Ordinary,
            model_origin: None,
            name: name.into(),
            linkage: Linkage::Internal,
            fields: vec![("value".into(), field)],
            copy: false,
            plain: false,
            linear: false,
            invariants: vec![],
        };
        p.generics.structs.push(GenericStructDecl {
            union: false,
            parameters: vec![parameter("T")],
            indices: vec![],
            bounds: vec![],
            definition: definition("Wrap", Ty::Param("T".into())),
        });
        p.generics.structs.push(GenericStructDecl {
            union: false,
            parameters: vec![parameter("T")],
            indices: vec![],
            bounds: vec![],
            definition: definition(
                "Rec",
                Ty::Assoc(
                    "Family".into(),
                    Box::new(wrap(Ty::Apply(
                        "Rec".into(),
                        vec![Ty::Param("T".into())],
                        vec![],
                    ))),
                    vec![],
                    vec![],
                    "Out".into(),
                    vec![],
                ),
            ),
        });
        assert!(check(&p).is_err());
        // With no class prerequisite, the constant output ends this query.
        p.generics.impls[0].parameters[0].discard = false;
        assert!(check(&p).is_ok());
    }
}
