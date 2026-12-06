//! A direct call captures input models before introducing any returned values.
use super::*;
pub(super) struct Transition {
    pub(super) requirement: Option<Term>,
    pub(super) binders: Vec<(control::Origin, Term)>,
}

impl Transition {
    pub(super) fn update_places(&self, locals: &mut Locals) -> Result<()> {
        for (origin, _) in &self.binders {
            *locals = shifted(locals)?;
            if let control::Origin::CallFinal(place) | control::Origin::CallResult(place) = origin {
                let slot = locals
                    .get_mut(place)
                    .ok_or("typed postcondition: missing call output place")?;
                slot.value = Some(Term::Bound { index: 0 });
            }
        }
        Ok(())
    }
}

impl Derivation<'_> {
    pub(super) fn call_transition(
        &self,
        destination: &str,
        destination_type: &Ty,
        call: &crate::RVal,
        mut capture: impl FnMut(&Operand, &Ty) -> Result<Term>,
    ) -> Result<Transition> {
        let (callee, actuals) = self.callee(call)?;
        if callee.ret_mode == Mode::Mut {
            return Err("typed exclusive call requires a release-time contract".into());
        }
        contract_shape(&callee)?;
        if destination_type != &callee.ret {
            return Err("typed postcondition: call result type mismatch".into());
        }
        if callee.params.len() != actuals.len() {
            return Err("typed postcondition: wrong call arity".into());
        }
        let mut arguments = Vec::with_capacity(actuals.len());
        let mut outputs = Vec::new();
        for (formal, actual) in callee.params.iter().zip(actuals) {
            let value = match (formal.mode, actual) {
                (Mode::Val, crate::Arg::Val(o)) => capture(o, &formal.ty)?,
                (Mode::Shr, crate::Arg::Shr(Place::Loc(x)))
                | (Mode::Mut, crate::Arg::Mut(Place::Loc(x))) => {
                    if formal.mode == Mode::Mut {
                        outputs.push((x.as_str(), &formal.ty));
                    }
                    capture(&Operand::Copy(Place::Loc(x.clone())), &formal.ty)?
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
        let final_count = outputs.len();
        outputs.push((destination, &callee.ret));
        let mut binders = Vec::with_capacity(outputs.len() + usize::from(guarantee.is_some()));
        for (index, (place, ty)) in outputs.into_iter().enumerate() {
            let domain = loops::shifts(&self.declarations.model(&self.models, ty)?, index)?;
            let origin = if index == final_count {
                control::Origin::CallResult(place.to_owned())
            } else {
                control::Origin::CallFinal(place.to_owned())
            };
            binders.push((origin, domain));
            if let Some(predicate) = guarantee.take() {
                guarantee = Some(app(shift(&predicate, 0)?, Term::Bound { index: 0 }));
            }
        }
        if let Some(fact) = guarantee {
            binders.push((control::Origin::CallGuarantee, fact));
        }
        Ok(Transition {
            requirement: required,
            binders,
        })
    }

    pub(super) fn check_call<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        destination: &str,
        call: &crate::RVal,
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let ty = &locals
            .get(destination)
            .ok_or("typed postcondition: missing call destination")?
            .ty;
        let transition =
            self.call_transition(destination, ty, call, |o, _| self.value(locals, o))?;
        let call_start = if TRACE && transition.requirement.is_some() {
            let control = trace
                .as_ref()
                .and_then(|t| t.control.as_ref())
                .ok_or("typed call requirements need a conjunction in the proof plan")?;
            Some(control.steps.len())
        } else {
            None
        };

        transition.update_places(locals)?;
        for (origin, domain) in &transition.binders {
            if let Some(trace) = trace.as_mut() {
                trace.intro(domain.clone(), origin.clone());
            }
        }
        let count = transition.binders.len();
        let frame = loops::shift_derivation(self, count)?;
        let entry = inputs
            .iter()
            .map(|t| loops::shifts(t, count))
            .collect::<Result<Vec<_>>>()?;
        let goal = frame.body::<TRACE>(locals, &entry, rest, trace.as_deref_mut())?;
        let continuation = transition
            .binders
            .into_iter()
            .rev()
            .fold(goal, |g, (_, domain)| pi(domain, g));
        if let Some(premise) = transition.requirement {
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
