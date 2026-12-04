//! Candidate dependent elimination for the finite enum payload representation.
//! Projections and existing recursors select the actual variant. A caller must
//! still submit the assembled term and its result type to the proof kernel.
use super::*;

pub fn eliminate(
    level: u32,
    variants: &[Vec<Term>],
    motive: &Term,
    handlers: &[Term],
    payload: Term,
) -> Result<Term> {
    if variants.len() != handlers.len() {
        return Err("logical match: exactly one handler per variant is required".into());
    }
    let unit = c("PUnit", &[1]);
    let Some((fields, rest)) = variants.split_first() else {
        let impossible = apps(
            c("PSigma.fst", &[0, 1]),
            [c("False", &[]), lam(c("False", &[]), unit), payload.clone()],
        );
        return Ok(apps(
            c("False.elim", &[level]),
            [app(motive.clone(), payload), impossible],
        ));
    };
    let first = product_type(fields, unit.clone())?;
    let tail = enum_payload_type(rest)?;
    let family = enum_family(&first, &tail)?;
    let pair = |tag, data, depth| -> Result<Term> {
        Ok(apps(
            c("PSigma.mk", &[1, 1]),
            [c("Bool", &[]), shift(&family, depth, 0)?, tag, data],
        ))
    };
    let bool_motive = lam(
        c("Bool", &[]),
        pi(
            app(shift(&family, 1, 0)?, Term::Bound { index: 0 }),
            app(
                shift(motive, 2, 0)?,
                pair(Term::Bound { index: 1 }, Term::Bound { index: 0 }, 2)?,
            ),
        ),
    );
    let lifted_fields = fields
        .iter()
        .map(|ty| shift(ty, 1, 0))
        .collect::<Result<Vec<_>>>()?;
    let arguments = (0..fields.len())
        .map(|i| project(&lifted_fields, &unit, Term::Bound { index: 0 }, i))
        .collect::<Result<Vec<_>>>()?;
    let first_branch = lam(first, apps(shift(&handlers[0], 1, 0)?, arguments));
    let tail_motive = lam(
        tail.clone(),
        app(
            shift(motive, 1, 0)?,
            pair(c("Bool.true", &[]), Term::Bound { index: 0 }, 1)?,
        ),
    );
    let lifted_rest = rest
        .iter()
        .map(|fields| fields.iter().map(|ty| shift(ty, 1, 0)).collect())
        .collect::<Result<Vec<_>>>()?;
    let lifted_handlers = handlers[1..]
        .iter()
        .map(|handler| shift(handler, 1, 0))
        .collect::<Result<Vec<_>>>()?;
    let tail_branch = lam(
        tail,
        eliminate(
            level,
            &lifted_rest,
            &shift(&tail_motive, 1, 0)?,
            &lifted_handlers,
            Term::Bound { index: 0 },
        )?,
    );
    let tag = apps(
        c("PSigma.fst", &[1, 1]),
        [c("Bool", &[]), family.clone(), payload.clone()],
    );
    let data = apps(c("PSigma.snd", &[1, 1]), [c("Bool", &[]), family, payload]);
    Ok(apps(
        c("Bool.rec", &[level]),
        [bool_motive, first_branch, tail_branch, tag, data],
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn n(value: u32) -> Term {
        Term::Nat {
            value: value.to_string(),
        }
    }

    #[test]
    fn logical_enum_elimination_checks_all_actual_variants() {
        let variants = vec![
            vec![],
            vec![c("Nat", &[])],
            vec![c("Nat", &[]), c("Bool", &[])],
        ];
        let model = enum_payload_type(&variants).unwrap();
        let motive = lam(model.clone(), c("Nat", &[]));
        let handlers = vec![
            n(0),
            lam(c("Nat", &[]), Term::Bound { index: 0 }),
            lam(c("Nat", &[]), lam(c("Bool", &[]), Term::Bound { index: 1 })),
        ];
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        for (index, values, expected) in [
            (0, vec![], 0),
            (1, vec![n(7)], 7),
            (2, vec![n(9), c("Bool.true", &[])], 9),
        ] {
            let payload = enum_payload_value(&variants, index, &values).unwrap();
            let value = eliminate(1, &variants, &motive, &handlers, payload).unwrap();
            let certificate = apps(c("Eq.refl", &[1]), [c("Nat", &[]), n(expected)]);
            let goal = |expected| apps(c("Eq", &[1]), [c("Nat", &[]), value.clone(), n(expected)]);
            env.check(certificate.clone(), goal(expected)).unwrap();
            assert!(env.check(certificate, goal(expected + 1)).is_err());
        }
        assert!(eliminate(1, &variants, &motive, &handlers[1..], n(0)).is_err());
        let mut malformed = handlers;
        malformed[0] = c("Bool.true", &[]);
        let payload = enum_payload_value(&variants, 1, &[n(7)]).unwrap();
        let value = eliminate(1, &variants, &motive, &malformed, payload).unwrap();
        assert!(
            env.check(value, c("Nat", &[])).is_err(),
            "an unselected wrong-typed arm still needs checking"
        );
    }
}
