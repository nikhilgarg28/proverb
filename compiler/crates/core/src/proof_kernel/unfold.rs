//! Untrusted construction of checked, pointwise definition equations.
//!
//! No kernel reduction or axiom is added here. Both the supplied function and
//! its equation are fields of an opaque dependent pair. Their constructor is
//! checked by the ordinary kernel. Source access to the equation is a separate
//! frontend check; the quantified equation is never an automatic proof fact.
use super::{CheckedLogicEnv, Definition, Level, Term, seal};

fn c(name: &str, levels: Vec<Level>) -> Term {
    Term::Constant {
        name: name.into(),
        levels,
    }
}
fn app(f: Term, arg: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    }
}
fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, app)
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}

pub fn equation_name(name: &str) -> String {
    format!("$unfold equation {name}")
}

fn package_name(name: &str) -> String {
    format!("$unfold package {name}")
}

/// The body of the logic fn `name`, from the values of definitions: that
/// of a sealed one is in its package ([`definition`]).
pub fn body(name: &str, value: &mut dyn FnMut(&str) -> Option<Term>) -> Option<Term> {
    match value(&package_name(name)) {
        Some(Term::LetE { value, .. }) => Some(*value),
        _ => value(name),
    }
}

pub fn result_level(
    env: &mut CheckedLogicEnv,
    d: &Definition,
    arity: usize,
) -> Result<Level, String> {
    let (mut ty, mut value): (&Term, &Term) = (&d.r#type, &d.value);
    let mut domains = vec![];
    for _ in 0..arity {
        let (Term::Pi { domain, body }, Term::Lam { body: v, .. }) = (ty, value) else {
            return Err(
                "the supplied definition does not have its declared parameter telescope".into(),
            );
        };
        domains.push((**domain).clone());
        ty = body;
        value = v;
    }
    let mut term = ty.clone();
    for domain in domains.iter().rev() {
        term = lam(domain.clone(), term);
    }
    // The producer needs the sort under the declaration's own
    // parameters. No checked term may escape that telescope.
    env.own();
    let context = super::Context {
        level_params: d.level_params,
        ..Default::default()
    };
    let term = env.kernel.input_under(&context, &term)?;
    let ty = env.kernel.infer(term)?;
    let inferred = env.kernel.output(ty);
    let mut sort = &inferred;
    for _ in domains {
        let Term::Pi { body, .. } = sort else {
            return Err("invalid definition telescope".into());
        };
        sort = body;
    }
    let Term::Sort { level } = sort else {
        return Err("definition result is not a type".into());
    };
    Ok(level.clone())
}

/// `result_level` is the sort of the result type under the parameter telescope,
/// not the sort of the entire function type. Incorrect annotations fail normal
/// admission. The input definition's body has already been checked by the
/// producer, and the complete output must still be checked by its consumer.
pub fn definition(
    d: &Definition,
    definition_level: impl Into<Level>,
    result_level: impl Into<Level>,
    arity: usize,
) -> Result<Vec<Definition>, String> {
    let mut domains = vec![];
    let (mut ty, mut value): (&Term, &Term) = (&d.r#type, &d.value);
    for _ in 0..arity {
        let (
            Term::Pi { domain, body },
            Term::Lam {
                body: value_body, ..
            },
        ) = (ty, value)
        else {
            return Err(
                "the supplied definition does not have its declared parameter telescope".into(),
            );
        };
        domains.push((**domain).clone());
        ty = body;
        value = value_body;
    }
    let result_level = result_level.into();
    let call = apps(
        c(&d.name, (0..d.level_params).map(Level::param).collect()),
        (0..domains.len()).rev().map(|index| Term::Bound {
            index: index as u32,
        }),
    );
    let mut equation = apps(
        c("Eq", vec![result_level.clone()]),
        [ty.clone(), call, value.clone()],
    );
    let mut proof = apps(
        c("Eq.refl", vec![result_level]),
        [ty.clone(), value.clone()],
    );
    for domain in domains.into_iter().rev() {
        equation = pi(domain.clone(), equation);
        proof = lam(domain, proof);
    }
    let mut transparent = d.clone();
    // Only the checked pair constructor sees this definition. No source proof
    // environment ever receives the raw transparent field.
    transparent.opaque_body = false;
    Ok(seal::over_levels(
        package_name(&d.name),
        &[
            (transparent, definition_level.into()),
            (
                Definition {
                    level_params: d.level_params,
                    name: equation_name(&d.name),
                    r#type: equation.into(),
                    value: proof.into(),
                    opaque_body: true,
                },
                0.into(),
            ),
        ],
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::{Request, check};
    #[test]
    fn result_universe_stays_open_under_the_definition_binders() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let sort = Term::Sort {
            level: Level::param(0),
        };
        let mut d = Definition {
            level_params: 1,
            name: "identity".into(),
            r#type: pi(
                sort.clone(),
                pi(Term::Bound { index: 0 }, Term::Bound { index: 1 }),
            )
            .into(),
            value: lam(
                sort,
                lam(Term::Bound { index: 0 }, Term::Bound { index: 0 }),
            )
            .into(),
            opaque_body: false,
        };
        assert_eq!(result_level(&mut env, &d, 2).unwrap(), Level::param(0));
        d.level_params = 0;
        assert!(result_level(&mut env, &d, 2).is_err());
    }

    fn n(x: u32) -> Term {
        Term::Nat {
            value: x.to_string(),
        }
    }
    fn eq(left: Term, right: Term) -> Term {
        apps(c("Eq", vec![1.into()]), [c("Nat", vec![]), left, right])
    }

    #[test]
    fn pointwise_equations_are_checked_and_do_not_make_bodies_transparent() {
        let d = Definition {
            level_params: 0,
            name: "next".into(),
            r#type: pi(c("Nat", vec![]), c("Nat", vec![])).into(),
            value: lam(
                c("Nat", vec![]),
                apps(c("Nat.add", vec![]), [Term::Bound { index: 0 }, n(1)]),
            )
            .into(),
            opaque_body: true,
        };
        let definitions = definition(&d, 1, 1, 1).unwrap();
        let term = app(c(&equation_name("next"), vec![]), n(4));
        let ty = eq(app(c("next", vec![]), n(4)), n(5));
        assert!(
            check(&Request {
                inductives: vec![],
                definitions: definitions.clone(),
                level_params: 0,
                reserved: vec![],
                term: term.clone(),
                r#type: ty.clone()
            })
            .is_ok()
        );
        for (term, ty) in [
            (term, eq(app(c("next", vec![]), n(6)), n(5))),
            (
                apps(c("Eq.refl", vec![1.into()]), [c("Nat", vec![]), n(5)]),
                ty,
            ),
        ] {
            assert!(
                check(&Request {
                    inductives: vec![],
                    definitions: definitions.clone(),
                    level_params: 0,
                    reserved: vec![],
                    term,
                    r#type: ty
                })
                .is_err()
            );
        }
        let bad = definition(&d, 1, 0, 1).unwrap();
        assert!(
            check(&Request {
                inductives: vec![],
                definitions: bad,
                level_params: 0,
                reserved: vec![],
                term: c("True.intro", vec![]),
                r#type: c("True", vec![])
            })
            .is_err()
        );
    }
}
