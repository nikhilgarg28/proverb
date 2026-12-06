//! Candidate dependent elimination for the finite enum payload representation.
//! Projections and existing recursors select the actual variant. A caller must
//! still submit the assembled term and its result type to the proof kernel.
use super::*;

/// A model value whose branches can use the equation for the actual
/// constructor. The equations are premises of an ordinary eliminator.
pub struct Observed<'a> {
    variants: &'a [Vec<Term>],
    payload_type: Term,
    tail_type: Term,
    tail: Term,
    value: Term,
    pub ty: Term,
}

impl<'a> Observed<'a> {
    pub fn new(variants: &'a [Vec<Term>], origin: &ModelOrigin, value: Term) -> Result<Self> {
        let payload_type = enum_payload_type(variants)?;
        let (tail_type, _) = marker(origin)?;
        let fields = std::slice::from_ref(&payload_type);
        let ty = product_type(fields, tail_type.clone())?;
        let tail = suffix(fields, &tail_type, value.clone(), 1)?;
        Ok(Self {
            variants,
            payload_type,
            tail_type,
            tail,
            value,
            ty,
        })
    }

    fn with_payload(&self, payload: Term, depth: u32) -> Result<Term> {
        product_value(
            &[shift(&self.payload_type, depth, 0)?],
            shift(&self.tail_type, depth, 0)?,
            &[payload],
            shift(&self.tail, depth, 0)?,
        )
    }

    fn equation(&self, constructor: Term, depth: u32) -> Result<Term> {
        Ok(apps(
            c("Eq", &[1]),
            [
                shift(&self.ty, depth, 0)?,
                shift(&self.value, depth, 0)?,
                constructor,
            ],
        ))
    }

    pub fn branch(&self, variant: usize, fields: &[Term]) -> Result<(Term, Term)> {
        let depth = fields
            .len()
            .try_into()
            .map_err(|_| "too many enum fields")?;
        let variants = self
            .variants
            .iter()
            .map(|types| types.iter().map(|ty| shift(ty, depth, 0)).collect())
            .collect::<Result<Vec<Vec<_>>>>()?;
        let constructor =
            self.with_payload(enum_payload_value(&variants, variant, fields)?, depth)?;
        Ok((self.equation(constructor.clone(), depth)?, constructor))
    }

    /// The same constructor equation with the observed value, its model and
    /// the selected fields already in one telescope.
    pub fn guard_for(&self, variant: usize, fields: &[Term]) -> Result<Term> {
        let payload = enum_payload_value(self.variants, variant, fields)?;
        self.equation(self.with_payload(payload, 0)?, 0)
    }

    pub fn finish(&self, level: u32, result: &Term, handlers: &[Term]) -> Result<Term> {
        let payload = project(
            std::slice::from_ref(&self.payload_type),
            &self.tail_type,
            self.value.clone(),
            0,
        )?;
        let constructor = self.with_payload(Term::Bound { index: 0 }, 1)?;
        let motive = lam(
            self.payload_type.clone(),
            pi(self.equation(constructor, 1)?, shift(result, 2, 0)?),
        );
        Ok(app(
            eliminate(level, self.variants, &motive, handlers, payload)?,
            apps(c("Eq.refl", &[1]), [self.ty.clone(), self.value.clone()]),
        ))
    }
}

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
    // When each handler constructs a type or proposition the motive can be
    // constant. Keep it constant down the right spine instead of embedding
    // a reconstructed constructor at each step.
    let sort = match motive {
        Term::Lam { body, .. } if matches!(body.as_ref(), Term::Sort { .. }) => Some(body.as_ref()),
        _ => None,
    };
    let unit = c("PUnit", &[1]);
    let Some((fields, rest)) = variants.split_first() else {
        let impossible = apps(
            c("PSigma.fst", &[0, 1]),
            [c("False", &[]), lam(c("False", &[]), unit), payload.clone()],
        );
        return Ok(apps(
            c("False.elim", &[level]),
            [
                sort.cloned()
                    .unwrap_or_else(|| app(motive.clone(), payload)),
                impossible,
            ],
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
    let branch_result = match sort {
        Some(sort) => sort.clone(),
        None => app(
            shift(motive, 2, 0)?,
            pair(Term::Bound { index: 1 }, Term::Bound { index: 0 }, 2)?,
        ),
    };
    let bool_motive = lam(
        c("Bool", &[]),
        pi(
            app(shift(&family, 1, 0)?, Term::Bound { index: 0 }),
            branch_result,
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
    let tail_result = match sort {
        Some(sort) => sort.clone(),
        None => app(
            shift(motive, 1, 0)?,
            pair(c("Bool.true", &[]), Term::Bound { index: 0 }, 1)?,
        ),
    };
    let tail_motive = lam(tail.clone(), tail_result);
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

    #[test]
    fn dependent_enum_handlers_reconstruct_the_observed_tag() {
        let variants = vec![vec![c("Nat", &[])], vec![c("Nat", &[])]];
        let origin = ModelOrigin {
            name: "Packet".into(),
            arguments: vec![],
        };
        let subject = Observed::new(&variants, &origin, Term::Bound { index: 0 }).unwrap();
        let convert = |exchange_tags: bool| {
            let handlers = (0..2)
                .map(|index| {
                    let variant = if exchange_tags { 1 - index } else { index };
                    let (guard, value) = subject
                        .branch(variant, &[Term::Bound { index: 0 }])
                        .unwrap();
                    lam(c("Nat", &[]), lam(guard, shift(&value, 1, 0).unwrap()))
                })
                .collect::<Vec<_>>();
            lam(
                subject.ty.clone(),
                subject.finish(1, &subject.ty, &handlers).unwrap(),
            )
        };
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let converter_type = pi(subject.ty.clone(), subject.ty.clone());
        env.check(convert(false), converter_type.clone()).unwrap();
        assert!(env.check(convert(true), converter_type).is_err());
        let payload_type = enum_payload_type(&variants).unwrap();
        let (marker_type, marker) = marker(&origin).unwrap();
        for variant in 0..2 {
            let payload = enum_payload_value(&variants, variant, &[n(255)]).unwrap();
            let packet = product_value(
                std::slice::from_ref(&payload_type),
                marker_type.clone(),
                &[payload],
                marker.clone(),
            )
            .unwrap();
            let reconstructed = app(convert(false), packet.clone());
            let goal = apps(
                c("Eq", &[1]),
                [subject.ty.clone(), reconstructed, packet.clone()],
            );
            let reflexive = apps(c("Eq.refl", &[1]), [subject.ty.clone(), packet]);
            env.check(reflexive, goal).unwrap();
        }
    }
}
