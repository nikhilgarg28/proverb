//! Untrusted construction of a file's opaque logical interface.
//!
//! A dependent pair holds each definition and the laws that mention it. The
//! complete value is checked before the pair becomes opaque. Exported names
//! are projections, so clients retain dependent signatures without seeing
//! implementation bodies. This builder grants no authority: its output must
//! pass normal declaration admission.
use super::{Definition, Level, Term};
use std::collections::{BTreeMap, HashMap};

/// Independent definitions need not share a dependent bundle. Partition by
/// type references and body references that require transparent definitions.
/// Already-opaque dependencies with file-independent types may be sealed
/// separately. Components are emitted
/// in dependency order; a component cycle conservatively joins the remaining
/// fields. Declaration order inside a bundle is preserved. As with
/// `definitions`, the resulting declarations still require kernel admission.
pub fn file(bundle_prefix: &str, fields: &[(Definition, u32)]) -> Vec<Definition> {
    fn root(parents: &mut [usize], i: usize) -> usize {
        if parents[i] != i {
            parents[i] = root(parents, parents[i]);
        }
        parents[i]
    }
    fn references(t: &Term, visit: &mut impl FnMut(&str)) {
        match t {
            Term::Constant { name, .. } => visit(name),
            Term::App { r#fn: a, arg: b }
            | Term::Pi { domain: a, body: b }
            | Term::Lam { domain: a, body: b } => {
                references(a, visit);
                references(b, visit);
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => {
                references(r#type, visit);
                references(value, visit);
                references(body, visit);
            }
            Term::Sort { .. } | Term::Bound { .. } | Term::Nat { .. } => {}
        }
    }
    let names: HashMap<_, _> = fields
        .iter()
        .enumerate()
        .map(|(i, (d, _))| (d.name.as_str(), i))
        .collect();
    // An opaque value can still have a type that unfolds a local definition.
    // Sealing that definition before a client would lose a conversion the
    // original client relied on. Only split values whose types mention no
    // declarations from this file; this deliberately conservative criterion
    // keeps their type conversions unchanged.
    let independent_type: Vec<_> = fields
        .iter()
        .map(|(d, _)| {
            let mut independent = true;
            references(&d.r#type, &mut |name| {
                if names.contains_key(name) {
                    independent = false;
                }
            });
            independent
        })
        .collect();
    let mut parents: Vec<_> = (0..fields.len()).collect();
    let mut dependencies = vec![Vec::<usize>::new(); fields.len()];
    for (i, (d, _)) in fields.iter().enumerate() {
        for (term, body) in [(&d.r#type, false), (&d.value, true)] {
            references(term, &mut |name| {
                if let Some(&j) = names.get(name) {
                    dependencies[i].push(j);
                    if !body || !fields[j].0.opaque_body || !independent_type[j] {
                        let (a, b) = (root(&mut parents, i), root(&mut parents, j));
                        parents[a.max(b)] = a.min(b);
                    }
                }
            });
        }
    }
    let groups: Vec<_> = (0..fields.len()).map(|i| root(&mut parents, i)).collect();
    let mut pending = BTreeMap::<usize, Vec<usize>>::new();
    for (i, group) in groups.iter().enumerate() {
        pending.entry(*group).or_default().push(i);
    }
    let mut output = vec![];
    while !pending.is_empty() {
        let ready = pending
            .iter()
            .find(|(group, ids)| {
                ids.iter().all(|i| {
                    dependencies[*i]
                        .iter()
                        .all(|j| groups[*j] == **group || !pending.contains_key(&groups[*j]))
                })
            })
            .map(|(group, _)| *group);
        if let Some(group) = ready {
            let component = pending
                .remove(&group)
                .unwrap()
                .iter()
                .map(|i| fields[*i].clone())
                .collect::<Vec<_>>();
            output.extend(definitions(format!("{bundle_prefix} {group}"), &component));
        } else {
            // Type/body grouping can introduce a component cycle even though
            // the original declarations are acyclic. Joining those still
            // pending retains the original checked construction order.
            let mut indices = pending.values().flatten().copied().collect::<Vec<_>>();
            indices.sort_unstable();
            let component = indices
                .iter()
                .map(|i| fields[*i].clone())
                .collect::<Vec<_>>();
            output.extend(definitions(
                format!("{bundle_prefix} {}", indices[0]),
                &component,
            ));
            break;
        }
    }
    output
}

fn constant(name: &str, levels: Vec<Level>) -> Term {
    Term::Constant {
        name: name.into(),
        levels,
    }
}
fn apps(name: &str, levels: Vec<Level>, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter()
        .fold(constant(name, levels), |f, a| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        })
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}

/// Replace references to preceding declarations by the corresponding binders.
/// Existing local binders retain their identity, including under dependent
/// annotations. An originally loose index remains loose after abstraction.
fn abstract_names(t: &Term, names: &[(String, u32)], depth: u32) -> Term {
    match t {
        Term::Constant { name, levels }
            if let Some(position) = names
                .iter()
                .rev()
                .position(|(n, arity)| n == name && *arity as usize == levels.len())
                && levels
                    .iter()
                    .enumerate()
                    .all(|(i, l)| *l == Level::param(i as u32)) =>
        {
            Term::Bound {
                index: depth + position as u32,
            }
        }
        Term::Bound { index } if *index >= depth => Term::Bound {
            index: index + names.len() as u32,
        },
        Term::App { r#fn, arg } => Term::App {
            r#fn: Box::new(abstract_names(r#fn, names, depth)),
            arg: Box::new(abstract_names(arg, names, depth)),
        },
        Term::Lam { domain, body } => lam(
            abstract_names(domain, names, depth),
            abstract_names(body, names, depth + 1),
        ),
        Term::Pi { domain, body } => Term::Pi {
            domain: Box::new(abstract_names(domain, names, depth)),
            body: Box::new(abstract_names(body, names, depth + 1)),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(abstract_names(r#type, names, depth)),
            value: Box::new(abstract_names(value, names, depth)),
            body: Box::new(abstract_names(body, names, depth + 1)),
        },
        _ => t.clone(),
    }
}
fn shifted(t: &Term, depth: u32) -> Term {
    match t {
        Term::Bound { index } if *index >= depth => Term::Bound { index: index + 1 },
        Term::App { r#fn, arg } => Term::App {
            r#fn: Box::new(shifted(r#fn, depth)),
            arg: Box::new(shifted(arg, depth)),
        },
        Term::Lam { domain, body } => lam(shifted(domain, depth), shifted(body, depth + 1)),
        Term::Pi { domain, body } => Term::Pi {
            domain: Box::new(shifted(domain, depth)),
            body: Box::new(shifted(body, depth + 1)),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(shifted(r#type, depth)),
            value: Box::new(shifted(value, depth)),
            body: Box::new(shifted(body, depth + 1)),
        },
        _ => t.clone(),
    }
}
fn level(fields: &[(Definition, Level)]) -> Level {
    if fields.is_empty() {
        Level::Num(0)
    } else {
        fields
            .iter()
            .fold(Level::Num(1), |l, (_, u)| l.join(u.clone()))
    }
}
fn pair_parts(fields: &[(Definition, Level)], names: &mut Vec<(String, u32)>) -> (Term, Term) {
    let first = &fields[0].0;
    let domain = abstract_names(&first.r#type, names, 0);
    names.push((first.name.clone(), first.level_params));
    let range = bundle_type(&fields[1..], names);
    names.pop();
    (domain.clone(), lam(domain, range))
}
fn bundle_type(fields: &[(Definition, Level)], names: &mut Vec<(String, u32)>) -> Term {
    let Some((_, u)) = fields.first() else {
        return constant("True", vec![]);
    };
    let (domain, family) = pair_parts(fields, names);
    apps(
        "PSigma",
        vec![u.clone(), level(&fields[1..])],
        [domain, family],
    )
}
fn bundle_value(fields: &[(Definition, Level)], names: &mut Vec<(String, u32)>) -> Term {
    let Some((first, u)) = fields.first() else {
        return constant("True.intro", vec![]);
    };
    let (domain, family) = pair_parts(fields, names);
    let value = abstract_names(&first.value, names, 0);
    names.push((first.name.clone(), first.level_params));
    let tail = bundle_value(&fields[1..], names);
    names.pop();
    Term::LetE {
        r#type: Box::new(domain.clone()),
        value: Box::new(value),
        body: Box::new(apps(
            "PSigma.mk",
            vec![u.clone(), level(&fields[1..])],
            [
                shifted(&domain, 0),
                shifted(&family, 0),
                Term::Bound { index: 0 },
                tail,
            ],
        )),
    }
}

/// Definitions must be in dependency order. The supplied sort levels are
/// annotations, checked again through the generated PSigma applications.
/// Neither a false field nor a bad level can make a checked interface.
pub fn definitions(bundle_name: String, fields: &[(Definition, u32)]) -> Vec<Definition> {
    let fields = fields
        .iter()
        .map(|(d, u)| (d.clone(), Level::Num(*u)))
        .collect::<Vec<_>>();
    over_levels(bundle_name, &fields)
}

/// A function and its equation share one level telescope. Project both
/// fields at those parameters, without specializing either declaration.
pub(super) fn over_levels(bundle_name: String, fields: &[(Definition, Level)]) -> Vec<Definition> {
    let level_params = fields.first().map_or(0, |f| f.0.level_params);
    let params = || (0..level_params).map(Level::param).collect();
    if fields.is_empty() {
        return vec![];
    }
    let mut output = vec![Definition {
        level_params,
        name: bundle_name.clone(),
        r#type: bundle_type(fields, &mut vec![]).into(),
        value: bundle_value(fields, &mut vec![]).into(),
        opaque_body: true,
    }];
    let mut current = constant(&bundle_name, params());
    for (i, (field, u)) in fields.iter().enumerate() {
        let (domain, family) = pair_parts(&fields[i..], &mut vec![]);
        let levels = vec![u.clone(), level(&fields[i + 1..])];
        let args = [domain, family, current.clone()];
        output.push(Definition {
            level_params,
            name: field.name.clone(),
            r#type: field.r#type.clone(),
            value: apps("PSigma.fst", levels.clone(), args.clone()).into(),
            opaque_body: false,
        });
        if i + 1 < fields.len() {
            // Name the checked suffix instead of copying every preceding
            // projection (and its dependent type) into every later export.
            // This is a transparent abbreviation, not an assumed field.
            let tail_name = format!("{bundle_name} tail {}", i + 1);
            output.push(Definition {
                level_params,
                name: tail_name.clone(),
                r#type: bundle_type(&fields[i + 1..], &mut vec![]).into(),
                value: apps("PSigma.snd", levels, args).into(),
                opaque_body: false,
            });
            current = constant(&tail_name, params());
        }
    }
    output
}
