//! A direct call captures input models before introducing any returned values.
use super::*;
#[derive(Clone)]
pub(super) struct PendingRelease {
    parent: String,
    predicate: Term,
    yielded: Term,
}

impl PendingRelease {
    pub(super) fn shifted(&self) -> Result<Self> {
        Ok(Self {
            parent: self.parent.clone(),
            predicate: shift(&self.predicate, 0)?,
            yielded: shift(&self.yielded, 0)?,
        })
    }
}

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

    pub(super) fn begin_accessor(
        &self,
        locals: &mut Locals,
        alias: &str,
        callee: &FnDecl,
        args: &[crate::Arg],
        trace: Option<&mut plan::Trace>,
    ) -> Result<Transition> {
        contract_shape(callee)?;
        let ([formal], [crate::Arg::Mut(Place::Loc(parent))]) = (callee.params.as_slice(), args)
        else {
            return Err("typed exclusive accessor requires one mutable parent".into());
        };
        let entry = locals
            .get(parent)
            .ok_or("typed exclusive accessor: missing parent")?;
        if formal.mode != Mode::Mut || formal.ty != entry.ty || locals.contains_key(alias) {
            return Err("typed exclusive accessor: invalid parent or alias".into());
        }
        let entry = entry
            .value
            .clone()
            .ok_or("typed exclusive accessor: unavailable parent")?;
        let contract = callee
            .typed_postcondition
            .as_ref()
            .ok_or("typed exclusive accessor requires a contract")?;
        let requirement = self.declarations.requirement(
            &self.models,
            &self.evidence,
            contract,
            std::slice::from_ref(&entry),
        )?;
        let predicate =
            self.declarations
                .apply(&self.models, &self.evidence, contract, &contract.condition)?;
        let domain = self.declarations.model(&self.models, &callee.ret)?;
        *locals = shifted(locals)?;
        locals.get_mut(parent).expect("checked parent").value = None;
        if let Some(trace) = trace {
            trace.remove(parent);
        }
        let yielded = Term::Bound { index: 0 };
        locals.insert(
            alias.to_owned(),
            Local {
                origin: LocalOrigin::Accessor(Box::new(PendingRelease {
                    parent: parent.clone(),
                    predicate: shift(&app(predicate, entry), 0)?,
                    yielded: yielded.clone(),
                })),
                ty: callee.ret.clone(),
                value: Some(yielded),
            },
        );
        Ok(Transition {
            requirement,
            binders: vec![(control::Origin::CallResult(alias.to_owned()), domain)],
        })
    }

    pub(super) fn end_accessor(
        &self,
        locals: &mut Locals,
        alias: &str,
        trace: Option<&mut plan::Trace>,
    ) -> Result<Transition> {
        let held = locals
            .remove(alias)
            .ok_or("typed release: missing accessor")?;
        let LocalOrigin::Accessor(r) = held.origin else {
            return Err("typed release requires an accessor".into());
        };
        let latest = held.value.ok_or("typed release: uninitialized accessor")?;
        let parent = locals
            .get(&r.parent)
            .ok_or("typed release: missing parent")?;
        let domain = self.declarations.model(&self.models, &parent.ty)?;
        let fact = [
            Term::Bound { index: 0 },
            shift(&r.yielded, 0)?,
            shift(&latest, 0)?,
        ]
        .into_iter()
        .fold(shift(&r.predicate, 0)?, app);
        let transition = Transition {
            requirement: None,
            binders: vec![
                (control::Origin::CallFinal(r.parent.clone()), domain),
                (control::Origin::CallGuarantee, fact),
            ],
        };
        transition.update_places(locals)?;
        if let Some(trace) = trace {
            trace.bind(&r.parent);
        }
        Ok(transition)
    }

    pub(super) fn check_call<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        destination: &str,
        call: &crate::RVal,
        rest: &[&Stmt],
        trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let ty = &locals
            .get(destination)
            .ok_or("typed postcondition: missing call destination")?
            .ty;
        let transition =
            self.call_transition(destination, ty, call, |o, _| self.value(locals, o))?;
        transition.update_places(locals)?;
        self.continue_call::<TRACE>(locals, inputs, transition, rest, trace)
    }

    pub(super) fn continue_call<const TRACE: bool>(
        &self,
        locals: &mut Locals,
        inputs: &[Term],
        transition: Transition,
        rest: &[&Stmt],
        mut trace: Option<&mut plan::Trace>,
    ) -> Result<Term> {
        let call_start = if TRACE && transition.requirement.is_some() {
            let control = trace
                .as_ref()
                .and_then(|t| t.control.as_ref())
                .ok_or("typed call requirements need a conjunction in the proof plan")?;
            Some(control.steps.len())
        } else {
            None
        };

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
