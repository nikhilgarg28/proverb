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

/// Under the accessor predicate's final four binders (entry parent, final
/// parent, yielded value, final value), select independently usable facts.
fn yield_predicate(term: &Term, binders: usize) -> Option<Term> {
    if binders != 0 {
        let Term::Lam { body, .. } = term else {
            return None;
        };
        return yield_predicate(body, binders - 1);
    }
    if let Term::App { r#fn, arg: right } = term
        && let Term::App {
            r#fn: head,
            arg: left,
        } = r#fn.as_ref()
        && matches!(head.as_ref(), Term::Constant {name, levels} if name == "And" && levels.is_empty())
    {
        return match (yield_predicate(left, 0), yield_predicate(right, 0)) {
            (Some(a), Some(b)) => Some(conjunction(a, b)),
            (one, None) | (None, one) => one,
        };
    }
    fn mentions_final(term: &Term, depth: u32) -> bool {
        match term {
            Term::Bound { index } => index.checked_sub(depth).is_some_and(|i| matches!(i, 0 | 2)),
            Term::App { r#fn, arg } => mentions_final(r#fn, depth) || mentions_final(arg, depth),
            Term::Lam { domain, body } | Term::Pi { domain, body } => {
                mentions_final(domain, depth) || mentions_final(body, depth + 1)
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => {
                mentions_final(r#type, depth)
                    || mentions_final(value, depth)
                    || mentions_final(body, depth + 1)
            }
            _ => false,
        }
    }
    (!mentions_final(term, 0)).then(|| term.clone())
}

impl Derivation<'_> {
    pub(super) fn call_transition(
        &self,
        destination: &str,
        destination_type: &Ty,
        callee: &FnDecl,
        actuals: &[crate::Arg],
        mut capture: impl FnMut(&Operand, &Ty) -> Result<Term>,
    ) -> Result<Transition> {
        if callee.ret_mode == Mode::Mut {
            return Err("typed exclusive call requires a release-time contract".into());
        }
        contract_shape(callee)?;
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
                (Mode::Shr, crate::Arg::Shr(place @ (Place::Loc(_) | Place::Field(..)))) => {
                    capture(&Operand::Copy(place.clone()), &formal.ty)?
                }
                (Mode::Mut, crate::Arg::Mut(Place::Loc(x))) => {
                    outputs.push((x.as_str(), &formal.ty));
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
        let contract = callee
            .typed_postcondition
            .as_ref()
            .and_then(TypedPostcondition::public_contract);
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
        for (index, (place, ty)) in outputs.iter().copied().enumerate() {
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
        guarantee = self.call_output_facts(&outputs, guarantee)?;
        if let Some(fact) = guarantee {
            binders.push((control::Origin::CallGuarantee, fact));
        }
        for &(place, ty) in &outputs[..final_count] {
            if let Some(&group) = CallOutputRanges::select(self.call_snapshots.finals, place) {
                let domain = self
                    .call_snapshots
                    .domain(group, ty, Mode::Mut, binders.len())?;
                binders.push((control::Origin::CallFinalSnapshot(place.to_owned()), domain));
            }
        }
        if let Some(&group) = CallOutputRanges::select(self.call_snapshots.selections, destination)
        {
            let domain =
                self.call_snapshots
                    .domain(group, &callee.ret, callee.ret_mode, binders.len())?;
            binders.push((
                control::Origin::CallSnapshot(destination.to_owned()),
                domain,
            ));
        }
        if let Some(paths) = CallOutputRanges::select(self.call_snapshots.fields, destination) {
            let program = self
                .declarations
                .program
                .ok_or("a call field snapshot needs a record declaration")?;
            for (fields, group) in paths {
                let ty = fields.iter().try_fold(callee.ret.clone(), |ty, field| {
                    snapshot_field_type(program, &ty, *field)
                })?;
                let domain =
                    self.call_snapshots
                        .domain(*group, &ty, callee.ret_mode, binders.len())?;
                binders.push((
                    control::Origin::CallFieldSnapshot(
                        destination.to_owned(),
                        callee.ret.clone(),
                        fields.clone(),
                    ),
                    domain,
                ));
            }
        }
        if let Some(variants) = CallOutputRanges::select(self.call_snapshots.variants, destination)
        {
            let program = self
                .declarations
                .program
                .ok_or("a call payload snapshot needs an enum declaration")?;
            for (variant, paths) in variants {
                for (fields, group) in paths {
                    let (field, rest) = fields
                        .split_first()
                        .ok_or("empty call payload snapshot path")?;
                    let payload = runtime_model::snapshot_payload_type(
                        program,
                        &callee.ret,
                        *variant,
                        *field,
                    )?;
                    let ty = rest.iter().try_fold(payload, |ty, field| {
                        snapshot_field_type(program, &ty, *field)
                    })?;
                    let bound = binders.len();
                    let carrier =
                        self.call_snapshots
                            .domain(*group, &ty, callee.ret_mode, bound)?;
                    let depth =
                        u32::try_from(bound).map_err(|_| "too many call snapshot binders")?;
                    let models = self
                        .models
                        .iter()
                        .map(|(name, model)| {
                            Ok((name.clone(), runtime_model::shift(model, depth, 0)?))
                        })
                        .collect::<Result<Models>>()?;
                    let root = Term::Bound {
                        index: depth - outputs.len() as u32,
                    };
                    let domain = enum_snapshot_domain(
                        program,
                        &models,
                        &callee.ret,
                        *variant,
                        root,
                        carrier,
                    )?;
                    binders.push((
                        control::Origin::CallVariantSnapshot(
                            destination.to_owned(),
                            callee.ret.clone(),
                            *variant,
                            fields.clone(),
                        ),
                        domain,
                    ));
                }
            }
        }
        Ok(Transition {
            requirement: required,
            binders,
        })
    }

    fn call_output_facts(
        &self,
        outputs: &[(&str, &Ty)],
        mut guarantee: Option<Term>,
    ) -> Result<Option<Term>> {
        let ranges = self.call_ranges;
        if ranges.result.is_empty() && ranges.finals.is_empty() {
            return Ok(guarantee);
        }

        // The outputs are in mutable formal order, with the return value last.
        // Every range is expressed under all output binders.
        let count = outputs.len();
        let mut selected = outputs
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(i, (name, ty))| {
                let paths = if i + 1 == count {
                    ranges.result
                } else {
                    ranges.finals
                };
                let fields = CallOutputRanges::select(paths.fields, name);
                let variants = CallOutputRanges::select(paths.variants, name);
                (fields.is_some() || variants.is_some()).then_some((i, ty, fields, variants))
            })
            .peekable();
        if selected.peek().is_none() {
            return Ok(guarantee);
        }

        let program = self.declarations.program;
        let models = self
            .models
            .iter()
            .map(|(name, model)| Ok((name.clone(), loops::shifts(model, count)?)))
            .collect::<Result<Models>>()?;
        for (i, ty, fields, variants) in selected {
            let index = u32::try_from(count - 1 - i).map_err(|_| "too many call outputs")?;
            let fields = fields.into_iter().flatten().map(|path| {
                integer_range_at_path(program, &models, ty, Term::Bound { index }, path)
            });
            let variants = variants.into_iter().map(|positions| {
                let p = program
                    .ok_or("typed postcondition: a call output range needs a declaration")?;
                enum_range(p, &models, ty, Term::Bound { index }, positions)
            });
            guarantee =
                conjoin_ranges(guarantee.into_iter().map(Ok).chain(fields).chain(variants))?;
        }
        Ok(guarantee)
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
        if callee.params.len() != args.len() || locals.contains_key(alias) {
            return Err("typed exclusive accessor: wrong arity or duplicate alias".into());
        }
        let mut parent = None;
        let mut entries = Vec::with_capacity(args.len());
        for (formal, actual) in callee.params.iter().zip(args) {
            let value = match (formal.mode, actual) {
                (Mode::Mut, crate::Arg::Mut(Place::Loc(name))) if parent.is_none() => {
                    let slot = locals
                        .get(name)
                        .ok_or("typed exclusive accessor: missing parent")?;
                    if slot.ty != formal.ty {
                        return Err("typed exclusive accessor: wrong parent type".into());
                    }
                    let value = slot
                        .value
                        .clone()
                        .ok_or("typed exclusive accessor: unavailable parent")?;
                    parent = Some((name, value.clone()));
                    value
                }
                (Mode::Val, crate::Arg::Val(op)) => self.value(locals, op)?,
                _ => return Err(
                    "typed exclusive accessor requires a unique mutable local and owned arguments"
                        .into(),
                ),
            };
            entries.push(value);
        }
        let (parent, entry) =
            parent.ok_or("typed exclusive accessor requires one mutable parent")?;
        let contract = callee
            .typed_postcondition
            .as_ref()
            .and_then(TypedPostcondition::public_contract)
            .ok_or("typed exclusive accessor requires a contract")?;
        let requirement =
            self.declarations
                .requirement(&self.models, &self.evidence, contract, &entries)?;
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
        let mut binders = vec![(control::Origin::CallResult(alias.to_owned()), domain)];
        // Release specialization closes the same predicate by applying concrete
        // model and evidence arguments before removing their declarations.
        let mut head = &contract.condition;
        let mut supplied = Vec::new();
        while let Term::App { r#fn, arg } = head {
            supplied.push(arg.as_ref());
            head = r#fn;
        }
        let arity = supplied.len()
            + contract.models.len()
            + contract.snapshots.len()
            + contract.evidence.len()
            + entries.len()
            + 3;
        if let Some(early) = yield_predicate(head, arity) {
            let mut images = Vec::with_capacity(arity);
            images.extend(supplied.into_iter().rev().cloned());
            for ty in &contract.models {
                images.push(shift(&self.declarations.model(&self.models, ty)?, 0)?);
            }
            for ty in &contract.snapshots {
                images.push(shift(&self.declarations.snapshot(&self.evidence, ty)?, 0)?);
            }
            for bound in &contract.evidence {
                images.push(shift(
                    &self
                        .declarations
                        .witness(&self.models, &self.evidence, bound)?,
                    0,
                )?);
            }
            let initial = shift(&entry, 0)?;
            for value in &entries {
                images.push(shift(value, 0)?);
            }
            images.extend([initial, yielded.clone(), yielded.clone()]);
            let fact = join::substitute(&images, &early)?;
            binders.push((control::Origin::CallGuarantee, fact));
        }
        locals.insert(
            alias.to_owned(),
            Local {
                origin: LocalOrigin::Accessor(Box::new(PendingRelease {
                    parent: parent.clone(),
                    predicate: shift(&entries.into_iter().fold(predicate, app), 0)?,
                    yielded: yielded.clone(),
                })),
                ty: callee.ret.clone(),
                value: Some(yielded),
            },
        );
        if binders.len() == 2 {
            *locals = shifted(locals)?;
        }
        Ok(Transition {
            requirement,
            binders,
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
        let (callee, actuals) = self.callee(locals, call)?;
        let transition = self.call_transition(destination, ty, &callee, actuals, |o, _| {
            self.value(locals, o)
        })?;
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
