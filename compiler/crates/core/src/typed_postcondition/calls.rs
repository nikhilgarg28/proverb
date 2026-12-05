//! A direct call captures input models before introducing any returned values.
use super::*;
use std::borrow::Cow;

impl Derivation<'_> {
    pub(super) fn check_call<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        destination: &str,
        call: &crate::RVal,
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let (callee, actuals) = self.callee(call)?;
        contract_shape(&callee)?;
        if callee.params.len() != actuals.len() {
            return Err("typed postcondition: wrong call arity".into());
        }
        let mut arguments = Vec::with_capacity(actuals.len());
        let mut outputs = Vec::new();
        for (formal, actual) in callee.params.iter().zip(actuals) {
            let value = match (formal.mode, actual) {
                (Mode::Val, crate::Arg::Val(o)) => self.value(locals, o)?,
                (Mode::Shr, crate::Arg::Shr(Place::Loc(x)))
                | (Mode::Mut, crate::Arg::Mut(Place::Loc(x))) => {
                    if formal.mode == Mode::Mut {
                        outputs.push((x.as_str(), &formal.ty));
                    }
                    self.value(locals, &Operand::Copy(Place::Loc(x.clone())))?
                }
                _ => {
                    return Err(
                        "typed postcondition: unsupported argument mode or projection".into(),
                    );
                }
            };
            arguments.push(value);
        }
        let contract = callee.typed_postcondition.as_ref();
        let required = match contract {
            Some(post) => {
                self.declarations
                    .requirement(&self.models, &self.evidence, post, &arguments)?
            }
            None => None,
        };
        let mut guarantee = match contract {
            Some(post) => {
                let predicate =
                    self.declarations
                        .apply(&self.models, &self.evidence, post, &post.condition)?;
                Some(arguments.into_iter().fold(predicate, app))
            }
            None => None,
        };
        let call_start = if TRACE && required.is_some() {
            let control = trace
                .as_ref()
                .and_then(|t| t.control.as_ref())
                .ok_or("typed call requirements need a conjunction in the proof plan")?;
            Some(control.steps.len())
        } else {
            None
        };

        // Introduce final models in formal order, then the return value. Each
        // binder also updates the caller's current place. Old captures remain
        // fixed even when the result is assigned to the mutable argument.
        let finals = outputs.len();
        outputs.push((destination, &callee.ret));
        let mut frame = Cow::Borrowed(self);
        let mut entry = Cow::Borrowed(inputs);
        let mut domains = Vec::with_capacity(outputs.len() + 1);
        for (index, (place, ty)) in outputs.into_iter().enumerate() {
            let domain = frame.declarations.model(&frame.models, ty)?;
            if let Some(trace) = trace.as_mut() {
                let origin = if index == finals {
                    control::Origin::CallResult(place.to_owned())
                } else {
                    control::Origin::CallFinal(place.to_owned())
                };
                trace.intro(domain.clone(), origin);
            }
            domains.push(domain);
            frame = Cow::Owned(frame.shifted()?);
            entry = Cow::Owned(
                entry
                    .iter()
                    .map(|t| shift(t, 0))
                    .collect::<Result<Vec<_>>>()?,
            );
            *locals = shifted(locals)?;
            let slot = locals
                .get_mut(place)
                .ok_or("typed postcondition: undeclared call output place")?;
            slot.value = Some(Term::Bound { index: 0 });
            if let Some(pred) = guarantee.take() {
                guarantee = Some(app(shift(&pred, 0)?, Term::Bound { index: 0 }));
            }
        }
        if let Some(fact) = guarantee {
            if let Some(trace) = trace.as_mut() {
                trace.intro(fact.clone(), control::Origin::CallGuarantee);
            }
            domains.push(fact);
            frame = Cow::Owned(frame.shifted()?);
            entry = Cow::Owned(
                entry
                    .iter()
                    .map(|t| shift(t, 0))
                    .collect::<Result<Vec<_>>>()?,
            );
            *locals = shifted(locals)?;
        }
        let goal = frame.body::<TRACE>(locals, &entry, rest, trace.as_deref_mut())?;
        let continuation = domains
            .into_iter()
            .rev()
            .fold(goal, |goal, domain| pi(domain, goal));
        if let Some(premise) = required {
            if let Some(start) = call_start {
                let control = trace.unwrap().control.as_mut().unwrap();
                let right = control.steps.split_off(start);
                control.steps.push(control::Step::Split(
                    vec![control::Step::Goal(premise.clone())],
                    right,
                ));
            }
            Ok(conjunction(premise, continuation))
        } else {
            Ok(continuation)
        }
    }
}
