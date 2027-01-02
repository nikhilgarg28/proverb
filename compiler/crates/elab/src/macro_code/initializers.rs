//! Interpret a selected declaration or initializer list. Operand identities are meaningful
//! only during this invocation. Do not publish graph indices to later passes.
use super::{Compiled, DeclarationOp};
use proverb_eval::{
    Budget,
    expressions::{Application, Expansion},
};
use proverb_typed::place::{ExpansionFailure, Piece, Sequence};
use proverb_types::typed_out::macro_code::{EvaluatedBody, Implementation, Inputs};

use super::Projection;
use proverb_types::typed_out::macro_code::FieldRequirement;

use proverb_resolve::records::MethodCapture;
pub use proverb_types::typed_out::macro_code::SelectedMember;

// Handles are local to this guest execution. A method only retains the
// checked selector spelling or an input ordinal after decoding.
type Layout = std::collections::HashMap<u32, Option<std::sync::Arc<str>>>;
#[derive(Default)]
struct Outputs {
    methods: Vec<Selection>,
    records: std::collections::HashMap<u32, usize>,
}

type Requirement = (usize, Option<u32>, FieldRequirement);
type Effect = (Option<std::sync::Arc<str>>, FieldRequirement);

struct Selection {
    position: usize,
    record: u32,
    body: u32,
}

enum Context<'a> {
    Top,
    Outputs(&'a mut Outputs),
    Fields(&'a mut Layout),
    Methods(u32, &'a Layout),
}

pub type Parameter = (String, Vec<proverb_resolve::ItemId>);

pub(super) fn requirement_operands(
    out: &Expansion,
    message: bool,
    splices: &[u32],
    visits: &mut usize,
) -> Result<(u32, Option<String>), ExpansionFailure> {
    let (raw, message) = match (message, splices) {
        (false, [raw]) => (raw, None),
        (true, [raw, id]) => {
            let Some(Application::Text(text)) = id
                .checked_sub(out.inputs)
                .and_then(|i| out.applications.get(i as usize))
            else {
                return Err("invalid requirement message".into());
            };
            let text = text.as_str();
            *visits = visits
                .checked_sub(text.len())
                .ok_or("requirement messages exceed the placement limit")?;
            (raw, Some(text.to_owned()))
        }
        _ => return Err("invalid requirement operands".into()),
    };

    Ok((*raw, message))
}

impl Compiled {
    pub fn parameters(
        &self,
        name: &str,
        inputs: &Inputs,
        budget: Budget,
        mut visits: usize,
    ) -> Result<Vec<Parameter>, ExpansionFailure> {
        let (subject, _) = inputs.fields.as_ref().ok_or("expected a struct view")?;
        if self.parameter_views.get(name) != Some(subject) {
            return Err("expected a parameter sequence for this struct view".into());
        }
        let out = self.guest.evaluate(name, inputs, budget)?;
        self.read_parameters(&out, out.result, &mut visits)
    }

    fn read_parameters(
        &self,
        out: &Expansion,
        list: u32,
        visits: &mut usize,
    ) -> Result<Vec<Parameter>, ExpansionFailure> {
        use proverb_typed::place::SequenceError;
        let mut pending = Sequence::new(list);
        let mut result = Vec::new();
        const LIMIT: &str = "parameter sequence exceeds the placement limit";
        loop {
            let next = pending
                .next_piece(visits, |h| {
                    self.piece(out, h, |op, args| {
                        let (DeclarationOp::Parameter { bounds, .. }, [label]) = (op, args) else {
                            return None;
                        };
                        let Application::Text(name) = out
                            .applications
                            .get(label.checked_sub(out.inputs)? as usize)?
                        else {
                            return None;
                        };
                        Some((name.as_str(), bounds))
                    })
                })
                .map_err(|e| match e {
                    SequenceError::Invalid => "invalid parameter operand",
                    SequenceError::Exhausted => LIMIT,
                })?;
            let Some((name, bounds)) = next else {
                return Ok(result);
            };
            *visits = visits
                .checked_sub(name.len())
                .and_then(|n| n.checked_sub(bounds.len()))
                .ok_or(LIMIT)?;
            if !proverb_syntax::macros::identifier(name) {
                return Err("expected a generic parameter identifier".into());
            }
            result.push((name.to_string(), bounds.clone()));
        }
    }

    fn piece<'a, T>(
        &'a self,
        out: &'a Expansion,
        handle: u32,
        one: impl FnOnce(&'a DeclarationOp, &'a [u32]) -> Option<T>,
    ) -> Option<Piece<T>> {
        let (op, args) = constructor(out, handle)?;
        if self.sequences.contains(&op) {
            return match (op - self.sequences.start, args) {
                (0, []) => Some(Piece::Empty),
                (1, [left, right]) => Some(Piece::Append(*left, *right)),
                _ => None,
            };
        }
        let primitive = self.primitives.get(op.checked_sub(self.sequences.end)?)?;
        one(primitive, args).map(Piece::One)
    }

    /// Evaluate an ordinary Items helper on a checked declaration view. The
    /// signature is checked before erasure, including for an empty list.
    pub fn members(
        &self,
        name: &str,
        inputs: &Inputs,
        budget: Budget,
        visits: usize,
    ) -> Result<Vec<SelectedMember>, ExpansionFailure> {
        let (members, effects) = self.publication(name, inputs, budget, visits)?;
        if !effects.is_empty() {
            return Err("field requirements need a declaration consumer".into());
        }
        Ok(members)
    }

    pub(super) fn publication(
        &self,
        name: &str,
        inputs: &Inputs,
        budget: Budget,
        mut visits: usize,
    ) -> Result<(Vec<SelectedMember>, Vec<Effect>), ExpansionFailure> {
        let subject = inputs.fields.as_ref().map(|(slot, _)| *slot);
        let count = inputs.fields.as_ref().map_or(0, |(_, view)| view.fields);
        if self.member_views.get(name) != Some(&subject) {
            return Err("expected an item sequence for this declaration view".into());
        }
        let out = self.guest.evaluate(name, inputs, budget)?;
        let mut selected = Outputs::default();
        let members = self.outputs(&out, inputs, count, &mut visits, &mut selected)?;
        let owners = selected
            .methods
            .iter()
            .map(|m| m.record)
            .collect::<std::collections::HashSet<_>>();
        let mut effects = Vec::new();
        for (_, target, req) in self.requirements(&out, count, &mut visits)? {
            // A returned implementation will check its own requirements
            // with its actual evidence after all headers are installed.
            let name = if let Some(record) = target {
                if owners.contains(&record) {
                    continue;
                }
                let i = selected
                    .records
                    .get(&record)
                    .ok_or("requirement subject must be returned exactly once")?;
                Some(members[*i].name.clone())
            } else {
                None
            };
            effects.push((name, req));
        }
        Ok((members, effects))
    }

    fn requirements(
        &self,
        out: &Expansion,
        count: u32,
        visits: &mut usize,
    ) -> Result<Vec<Requirement>, ExpansionFailure> {
        let mut found = Vec::new();
        let first = out
            .inputs
            .checked_sub(count)
            .ok_or("missing field handles")?;
        if self
            .primitives
            .iter()
            .any(|op| matches!(op, DeclarationOp::Require(_)))
        {
            *visits = visits
                .checked_sub(out.applications.len())
                .ok_or("too many requirement operations")?;
            for (slot, application) in out.applications.iter().enumerate() {
                let Application::Quote { template, splices } = application else {
                    continue;
                };
                let Some(DeclarationOp::Require(site)) = (*template as usize)
                    .checked_sub(self.sequences.end)
                    .and_then(|i| self.primitives.get(i))
                else {
                    continue;
                };
                let (raw, message) = requirement_operands(out, site.message, splices, visits)?;
                let mut payload = None;
                let (record, field) = if site.expression.is_some() {
                    let earlier = |id: u32| {
                        id.checked_sub(out.inputs)
                            .and_then(|i| out.applications[..slot].get(i as usize))
                    };
                    let Some(Application::Payload { binding, field }) = earlier(raw) else {
                        return Err("an expression witness cannot select a field".into());
                    };
                    let Some(Application::Binding { variant, arity }) = earlier(*binding) else {
                        return Err("missing payload binding".into());
                    };
                    if field >= arity
                        || binding.checked_add(1).and_then(|id| id.checked_add(*field)) != Some(raw)
                    {
                        return Err("invalid payload requirement".into());
                    }
                    payload = Some(proverb_resolve::records::PayloadOrigin {
                        variant: *variant,
                        arity: *arity,
                        handle: raw,
                    });
                    (None, *field)
                } else if let Some((record, ordinal)) = generated_field(out, raw) {
                    (Some(record), ordinal)
                } else {
                    (
                        None,
                        raw.checked_sub(first)
                            .filter(|&i| i < count)
                            .ok_or("requirement does not name a subject field")?,
                    )
                };
                *visits = visits
                    .checked_sub(site.traits.len())
                    .ok_or("too many trait requirements")?;
                found.push((
                    slot,
                    record,
                    FieldRequirement {
                        payload,
                        field,
                        message,
                        site: site.clone(),
                    },
                ));
            }
        }
        Ok(found)
    }

    fn outputs(
        &self,
        out: &Expansion,
        inputs: &Inputs,
        count: u32,
        visits: &mut usize,
        selected: &mut Outputs,
    ) -> Result<Vec<SelectedMember>, ExpansionFailure> {
        let choices = inputs
            .choices
            .map(|len| {
                let (_, view) = inputs.fields.as_ref()?;
                let first = out
                    .inputs
                    .checked_sub(view.fields)?
                    .checked_sub(u32::try_from(view.parameters.len()).ok()?)?
                    .checked_sub(len)?;
                Some(first..first + len)
            })
            .unwrap_or(Some(0..0))
            .ok_or("invalid trait input range")?;
        self.read_sequence(
            out,
            out.result,
            count,
            visits,
            Context::Outputs(selected),
            choices,
        )
    }

    fn read_members(
        &self,
        out: &Expansion,
        list: u32,
        count: u32,
        mut visits: usize,
    ) -> Result<Vec<SelectedMember>, ExpansionFailure> {
        self.read_sequence(out, list, count, &mut visits, Context::Top, 0..0)
    }

    // A generic helper may forward its subject to another helper. Only
    // an identity projection of a captured type can preserve the handle.
    // Leave the original applications intact for evidence substitution.
    fn record_owner(
        &self,
        out: &Expansion,
        mut h: u32,
        visits: &mut usize,
    ) -> Result<u32, ExpansionFailure> {
        while let Some((index, args)) = constructor(out, h) {
            let Some(spec) = self.templates.get(index).filter(|s| s.index) else {
                break;
            };
            let proverb_typed::DeclKind::Fn(f) = &spec.template.kind else {
                break;
            };
            *visits = visits
                .checked_sub(args.len() + 1)
                .ok_or("implementation type exceeds the placement limit")?;
            let proverb_typed::Ty::Param(name) = spec.template.ty(f.ret) else {
                break;
            };
            let i = f
                .type_params
                .iter()
                .position(|p| &p.name == name)
                .ok_or("unknown captured subject")?;
            h = *args.get(i).ok_or("missing captured subject")?;
        }
        Ok(h)
    }

    // Field lists share the enclosing placement budget. Only top-level
    // declarations may open lists, bounding recursion even for invalid handles.
    fn read_sequence(
        &self,
        out: &Expansion,
        list: u32,
        count: u32,
        visits: &mut usize,
        mut context: Context<'_>,
        choices: std::ops::Range<u32>,
    ) -> Result<Vec<SelectedMember>, ExpansionFailure> {
        use proverb_typed::place::SequenceError;
        let first = out
            .inputs
            .checked_sub(count)
            // A nullary producer has neither a receiver nor field
            // handles. Its empty range cannot authorize any projection.
            .filter(|&v| v > 0 || (count == 0 && !matches!(context, Context::Top)))
            .ok_or("missing field handles")?;
        let mut pending = Sequence::new(list);
        let mut result = Vec::new();
        // Constructor sites may run repeatedly. Only the evaluation
        // handle distinguishes records produced by the same quotation.
        let mut records = std::collections::HashMap::new();
        let mut attachments = Vec::new();
        let nested = !matches!(context, Context::Top | Context::Outputs(_));
        const LIMIT: &str = "item sequence exceeds the placement limit";
        loop {
            let next = pending
                .next_piece(visits, |h| {
                    if let Context::Outputs(selected) = &mut context
                        && let Some((index, args)) = constructor(out, h)
                        && let Some(spec) = self.templates.get(index)
                        && let Some(site) = &spec.method
                        && spec.captures > 0
                    {
                        let record = *args.first()?;
                        selected.methods.push(Selection {
                            position: result.len(),
                            record,
                            body: h,
                        });
                        return Some(Piece::One((
                            site.clone(),
                            None,
                            &args[..0],
                            None,
                            true,
                            0,
                            record,
                        )));
                    }
                    self.piece(out, h, |op, args| {
                        if let DeclarationOp::Attach(site) = op {
                            let [target, _] = args else { return None; };
                            return Some((site.clone(), None, &args[1..], None, true, 0, *target));
                        }
                        let DeclarationOp::Member {
                            lists,
                            choices: slots,
                            site,
                            name,
                            fields,
                            constant,
                            ..
                        } = op
                        else {
                            return None;
                        };
                        let (name, args) = match name {
                            Some(s) => (s.as_ref(), args),
                            None => {
                                let (&label, tail) = args.split_first()?;
                                let Application::Text(s) = out
                                    .applications
                                    .get(label.checked_sub(out.inputs)? as usize)?
                                else {
                                    return None;
                                };
                                (s.as_str(), tail)
                            }
                        };
                        let (value, args) = if *constant {
                            let (&id, tail) = args.split_first()?;
                            let Application::Literal(proverb_eval::expressions::Scalar::Int(
                                value,
                            )) = out.applications.get(id.checked_sub(out.inputs)? as usize)?
                            else {
                                return None;
                            };
                            (Some(u64::try_from(*value).ok()?), tail)
                        } else {
                            (None, args)
                        };
                        if args.len() != fields + slots {
                            return None;
                        }
                        Some((site.clone(), Some(name), args, value, *lists, *slots, h))
                    })
                })
                .map_err(|e| match e {
                    SequenceError::Invalid => "invalid declaration operand",
                    SequenceError::Exhausted => LIMIT,
                })?;
            let Some((site, name, operands, constant, has_lists, slots, handle)) = next else {
                break;
            };
            let Some(name) = name else {
                if nested {
                    return Err("an implementation must be a top-level declaration".into());
                }
                *visits = visits.checked_sub(2).ok_or(LIMIT)?;
                let target = if operands.is_empty() {
                    let owner = self.record_owner(out, handle, visits)?;
                    let Context::Outputs(selected) = &mut context else {
                        return Err("expected an item output".into());
                    };
                    selected
                        .methods
                        .last_mut()
                        .ok_or("missing implementation")?
                        .record = owner;
                    owner
                } else {
                    handle
                };
                attachments.push((result.len(), target, site, operands.first().copied()));
                // Keep the original position until all receivers are known.
                result.push(None);
                continue;
            };
            *visits = visits
                .checked_sub(name.len())
                .and_then(|v| v.checked_sub(operands.len()))
                .ok_or(LIMIT)?;
            if !proverb_syntax::macros::identifier(name) {
                // The name comes from the checked program. Keep the
                // diagnostic on one line and bound its output size.
                let mut chars = name.chars().flat_map(char::escape_debug);
                let mut label: String = chars.by_ref().take(96).collect();
                if chars.next().is_some() {
                    label.push('…');
                }
                if name.is_empty() {
                    label.push_str("an empty name");
                }
                return Err(format!("{label} is not an identifier").into());
            }
            let (selections, operands) = operands.split_at(slots);
            let mut selected = Vec::new();
            for &operand in selections {
                let Some(Application::Range {
                    first,
                    len,
                    reversed,
                }) = operand
                    .checked_sub(out.inputs)
                    .and_then(|i| out.applications.get(i as usize))
                else {
                    return Err("expected a list of chosen traits".into());
                };
                let end = first.checked_add(*len).ok_or(LIMIT)?;
                if *first < choices.start || end > choices.end {
                    return Err("derive list belongs to a different input".into());
                }
                *visits = visits.checked_sub(*len as usize).ok_or(LIMIT)?;
                let mut indices: Vec<_> = (*first..end).map(|i| i - choices.start).collect();
                if *reversed {
                    indices.reverse()
                }
                selected.push(indices);
            }
            let mut lists = Vec::new();
            let operands = if has_lists {
                if nested {
                    return Err("a field list cannot contain a record".into());
                }
                let mut layout = Layout::new();
                for &operand in operands {
                    lists.push(self.read_sequence(
                        out,
                        operand,
                        count,
                        visits,
                        Context::Fields(&mut layout),
                        0..0,
                    )?);
                }
                records
                    .entry(handle)
                    .and_modify(|v| *v = None)
                    .or_insert(Some((result.len(), layout)));
                &[][..]
            } else {
                operands
            };
            let name: std::sync::Arc<str> = name.into();
            if let Context::Fields(layout) = &mut context {
                layout
                    .entry(handle)
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(name.clone()));
            }
            let mut fields = Vec::new();
            let mut captures = Vec::new();
            for &v in operands {
                let raw = constructor(out, v)
                    .and_then(|(op, args)| {
                        let primitive = self.primitives.get(op.checked_sub(self.sequences.end)?)?;
                        match (primitive, args) {
                            (DeclarationOp::Require(site), [input, tail @ ..])
                                if tail.len() == usize::from(site.message) =>
                            {
                                Some(*input)
                            }
                            _ => None,
                        }
                    })
                    .unwrap_or(v);
                let input = raw.checked_sub(first).filter(|&i| i < count);
                if let Context::Methods(receiver, layout) = &context {
                    captures.push(if raw == *receiver {
                        MethodCapture::Receiver
                    } else if matches!(raw.checked_sub(out.inputs).and_then(|i| out.applications.get(i as usize)), Some(Application::Range{first:start, len, reversed:false}) if *start == first && *len == count) {
                        MethodCapture::Subject
                    } else if let Some(i) = input {
                        MethodCapture::Input(i)
                    } else {
                        let field = layout.get(&raw).and_then(Option::as_ref)
                            .ok_or("the selected field must occur exactly once on the implementation receiver")?;
                        *visits = visits.checked_sub(field.len()).ok_or(LIMIT)?;
                        MethodCapture::Selector(field.clone())
                    });
                } else {
                    fields.push(input.ok_or("invalid declaration field handle")?);
                }
            }
            result.push(Some(SelectedMember {
                receiver: None,
                trait_body: false,
                captures,
                site,
                name,
                fields,
                lists,
                choices: selected,
                constant,
            }));
        }
        if let Context::Outputs(selected) = &mut context {
            selected.records.extend(
                records
                    .iter()
                    .filter_map(|(&h, r)| Some((h, r.as_ref()?.0))),
            );
        }
        for (position, target, site, methods) in attachments {
            let &(index, ref layout) = records
                .get(&target)
                .and_then(Option::as_ref)
                .ok_or("implementation receiver must be returned exactly once")?;
            let lists = if let Some(methods) = methods {
                vec![self.read_sequence(
                    out,
                    methods,
                    count,
                    visits,
                    Context::Methods(target, layout),
                    0..0,
                )?]
            } else {
                vec![]
            };
            let name = result[index]
                .as_ref()
                .ok_or("missing implementation receiver")?
                .name
                .clone();
            *visits = visits.checked_sub(name.len()).ok_or(LIMIT)?;
            result[position] = Some(SelectedMember {
                receiver: Some(index),
                captures: vec![],
                name,
                site,
                trait_body: lists.is_empty(),
                lists,
                constant: None,
                fields: vec![],
                choices: vec![],
            });
        }
        result
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| "incomplete declaration sequence".into())
    }

    /// An intermediate sequence may be partial or shared. Only the consumer
    /// of a complete struct construction can require exactly one assignment
    /// per field. Preserve order and different source and destination fields.
    pub fn initializers(
        &self,
        name: &str,
        inputs: &Inputs,
        receiver: u32,
        budget: Budget,
        visits: usize,
    ) -> Result<Vec<Projection>, ExpansionFailure> {
        let (subject, count) = inputs
            .fields
            .as_ref()
            .map(|(p, v)| (*p, v.fields))
            .ok_or("expected a struct view")?;
        if !self
            .views
            .get(name)
            .is_some_and(|pairs| pairs.contains(&(subject, receiver)))
        {
            return Err(
                "expected a matching struct view and receiver for this initializer list".into(),
            );
        }
        let out = self.guest.evaluate(name, inputs, budget)?;
        let first = out
            .inputs
            .checked_sub(count)
            .ok_or("missing field handles")?;
        if receiver >= first || subject >= first {
            return Err("invalid field view inputs".into());
        }
        self.read_initializers(&out, out.result, receiver, first, count, visits)
    }

    /// A method quote binds the actual receiver produced by this run.
    /// Handle equality is checked even if two variables have the same
    /// subject type and the same printed name.
    pub(super) fn implementation(
        self: &std::sync::Arc<Self>,
        name: &str,
        inputs: &Inputs,
        budget: Budget,
        visits: usize,
    ) -> Result<Implementation, ExpansionFailure> {
        let Some((0, subject)) = &inputs.fields else {
            return Err("expected the declaration as the first argument".into());
        };
        let count = subject.fields;
        let out = self.guest.evaluate(name, inputs, budget)?;
        let first = out
            .inputs
            .checked_sub(count)
            .filter(|&n| n > 0)
            .ok_or("missing subject")?;
        let mut visits = visits;
        let mut selections = Outputs::default();
        let selection = if let Some((position, name, site)) = &inputs.selection {
            let items = self.outputs(&out, inputs, count, &mut visits, &mut selections)?;
            let item = items
                .get(*position)
                .ok_or("missing implementation output")?;
            if !item.trait_body || item.name != *name || item.site != *site {
                return Err("implementation output changed after reservation".into());
            }
            Some(
                selections
                    .methods
                    .iter()
                    .find(|s| s.position == *position)
                    .ok_or("missing selected implementation")?,
            )
        } else {
            None
        };
        let selected = selection.map_or(out.result, |s| s.body);
        let generated = selection.map(|s| s.record);
        let primitive = |handle| {
            let (op, args) = constructor(&out, handle)?;
            let kind = self.primitives.get(op.checked_sub(self.sequences.end)?)?;
            Some((kind, args))
        };
        let (selected_body, parameters) =
            if let Some((DeclarationOp::WithParameters, &[list, body])) = primitive(selected) {
                let params = self.read_parameters(&out, list, &mut visits)?;
                (body, Some(params))
            } else {
                (selected, None)
            };
        // Requirements are effects of executing the guest. Even a
        // discarded witness must hold. Untaken paths contribute nothing.
        let mut requirements = vec![];
        let mut slots = vec![];
        for (slot, owner, req) in self.requirements(&out, count, &mut visits)? {
            if owner == generated {
                slots.push(slot);
                requirements.push(req);
            } else if generated.is_none() {
                return Err("requirement does not name a subject field".into());
            }
        }
        if let Some((index, operands)) = constructor(&out, selected_body)
            && let Some(spec) = self.templates.get(index)
            && let Some(name) = &spec.method
        {
            // Read the checked scalar from this invocation, including
            // when the selected constructor came from a helper.
            let result_count = if let Some(slot) = spec.result_count {
                let operand = operands
                    .get(slot)
                    .and_then(|id| id.checked_sub(out.inputs))
                    .and_then(|id| out.applications.get(id as usize));
                let Some(Application::Literal(proverb_eval::expressions::Scalar::Int(n))) = operand
                else {
                    return Err("expected a computed usize for the array length".into());
                };
                Some(u64::try_from(*n).map_err(|_| "array length is out of range")?)
            } else {
                None
            };
            let instantiated = result_count.map(|count| {
                let mut template = spec.template.clone();
                for ty in &mut template.tys {
                    if let proverb_typed::Ty::Array { len, .. } = ty
                        && matches!(len, proverb_typed::LenKey::Param(key) if key == proverb_types::typed_out::macro_code::RESULT_COUNT)
                    {
                        *len = proverb_typed::LenKey::Lit(count);
                    }
                }
                template
            });
            let program = self.clone();
            let spec_captures = spec.captures;
            // The hidden subject argument precedes both descriptor ranges.
            let descriptors = first
                .checked_sub(
                    u32::try_from(subject.parameters.len())
                        .map_err(|_| "too many generic parameters")?,
                )
                .ok_or("missing generic parameter handles")?;
            let written = 1
                + u32::from(inputs.options.is_some())
                + u32::try_from(inputs.constants.len()).map_err(|_| "too many scalar arguments")?;
            let subject_slot =
                generated.unwrap_or(descriptors.checked_sub(1).ok_or("missing subject index")?);
            let receiver = constructor(&out, selected_body)
                .and_then(|(_, operands)| operands.get(spec_captures))
                .copied()
                .filter(|&id| matches!(primitive(id), Some((DeclarationOp::Receiver, []))));
            return Ok(Implementation {
                parameters,
                requirements,
                constructor: name.clone(),
                result_count,
                body: EvaluatedBody::Expression(Box::new(
                    move |signature, has_receiver, subject, fields, node| {
                        let fail = |what: &str| proverb_typed::place::NotPlaced {
                            node,
                            what: what.into(),
                        };
                        let mut apps = program.applications(&out).map_err(|what| fail(&what))?;
                        if let Some(record) = generated {
                            let slot = record
                                .checked_sub(out.inputs)
                                .and_then(|index| apps.get_mut(index as usize))
                                .ok_or_else(|| fail("missing generated subject"))?;
                            if !matches!(slot, proverb_typed::place::Application::Declaration) {
                                return Err(fail("expected a record declaration"));
                            }
                            *slot = proverb_typed::place::Application::GeneratedSubject;
                        }
                        if let Some(placed) = &instantiated {
                            use proverb_typed::place::Application as App;
                            match apps.get_mut((selected_body - out.inputs) as usize) {
                                Some(
                                    App::Quote { template, .. }
                                    | App::Instantiated { template, .. },
                                ) => *template = placed,
                                _ => return Err(fail("missing array method template")),
                            }
                        }
                        for (app, source) in apps.iter_mut().zip(&out.applications) {
                            let Application::Quote { template, splices } = source else {
                                continue;
                            };
                            if matches!(
                                (*template as usize)
                                    .checked_sub(program.sequences.end)
                                    .and_then(|i| program.primitives.get(i)),
                                Some(DeclarationOp::Initialize)
                            ) {
                                let [field, value] = splices.as_ref() else {
                                    return Err(fail("invalid initializer operands"));
                                };
                                let field = if let Some(target) = generated {
                                    let Some((record, ordinal)) = generated_field(&out, *field)
                                    else {
                                        continue;
                                    };
                                    if target != record {
                                        continue;
                                    }
                                    ordinal
                                } else {
                                    field
                                        .checked_sub(first)
                                        .filter(|&i| i < count)
                                        .ok_or_else(|| fail("initializer outside the subject"))?
                                };
                                *app = proverb_typed::place::Application::Initializer {
                                    field,
                                    value: *value,
                                };
                            }
                        }
                        if fields.len() != slots.len() {
                            return Err(fail("missing resolved field requirements"));
                        }
                        for (&slot, field) in slots.iter().zip(fields) {
                            apps[slot] = proverb_typed::place::Application::Field(field);
                        }
                        if has_receiver {
                            let id = receiver.ok_or_else(|| {
                                fail("bind the method receiver with `Var::receiver()`")
                            })?;
                            // A declaration producer takes a Struct view followed
                            // by any options and one hidden subject index.
                            if generated.is_none() && descriptors != written + 1 {
                                return Err(fail("expected the producer's subject type"));
                            }
                            let slot = id
                                .checked_sub(out.inputs)
                                .and_then(|i| apps.get_mut(i as usize))
                                .ok_or_else(|| fail("missing receiver operation"))?;
                            *slot = proverb_typed::place::Application::Receiver(subject_slot);
                            // Only free reads name this receiver. Fresh
                            // receiver handles retain separate identities.
                            for (slot, application) in apps.iter_mut().zip(&out.applications) {
                                if let Application::Quote { template, splices } = application
                                    && splices.is_empty()
                                    && matches!(
                                        (*template as usize)
                                            .checked_sub(program.sequences.end)
                                            .and_then(|i| program.primitives.get(i)),
                                        Some(DeclarationOp::FragmentReceiver)
                                    )
                                {
                                    *slot =
                                        proverb_typed::place::Application::Receiver(subject_slot);
                                }
                            }
                        }
                        let (proverb_typed::DeclKind::Fn(method)
                        | proverb_typed::DeclKind::LogicFn(method)) = &signature.kind
                        else {
                            return Err(fail("expected a method signature"));
                        };
                        // The checked header occupies the first splice slots
                        // after helper type captures, independently of body reads.
                        let (_, operands) = constructor(&out, selected_body)
                            .ok_or_else(|| fail("missing method constructor"))?;
                        let parameters = operands
                            .get(spec_captures..)
                            .and_then(|s| s.get(..method.params.len()))
                            .ok_or_else(|| fail("missing method parameter operands"))?;
                        if subject.is_some() && generated.is_none() && descriptors != written + 1 {
                            return Err(fail("expected the producer's subject type"));
                        }
                        proverb_typed::place::compose_method_with_subject(
                            signature,
                            out.inputs,
                            parameters,
                            subject.map(|s| (subject_slot, s)),
                            &apps,
                            selected_body,
                            visits,
                        )
                    },
                )),
            });
        }
        if !requirements.is_empty()
            && !matches!(
                primitive(selected_body),
                Some((DeclarationOp::Members(_), _))
            )
        {
            return Err("field requirements need a computed member implementation".into());
        }
        let selected = primitive(selected_body);
        if let Some((DeclarationOp::Members(name), &[list])) = selected {
            return Ok(Implementation {
                parameters,
                requirements,
                constructor: name.clone(),
                result_count: None,
                body: EvaluatedBody::Members(self.read_members(&out, list, count, visits)?),
            });
        }
        let Some((DeclarationOp::Implementation(name), &[receiver, list])) = selected else {
            return Err("the macro did not return its implementation".into());
        };
        let projections = if matches!(primitive(receiver), Some((DeclarationOp::Receiver, []))) {
            self.read_initializers(&out, list, receiver, first, count, visits)
        } else {
            Err("bind the method receiver with `Var::receiver()`".into())
        };
        Ok(Implementation {
            parameters,
            requirements,
            constructor: name.clone(),
            result_count: None,
            body: EvaluatedBody::Initializers(projections),
        })
    }

    fn read_initializers(
        &self,
        out: &Expansion,
        list: u32,
        receiver: u32,
        first: u32,
        count: u32,
        mut visits: usize,
    ) -> Result<Vec<Projection>, ExpansionFailure> {
        let mut pending = Sequence::new(list);
        let mut result = Vec::new();
        let ordinal = |h: u32| h.checked_sub(first).filter(|&i| i < count);
        let part = |handle| {
            self.piece(out, handle, |op, args| {
                let primitive =
                    |op: usize| self.primitives.get(op.checked_sub(self.sequences.end)?);
                if op != &DeclarationOp::Initialize {
                    return None;
                }
                let [key, expr] = args else { return None };
                let (project, args) = constructor(out, *expr)?;
                if primitive(project)? != &DeclarationOp::Project {
                    return None;
                }
                let [base, field] = args else { return None };
                if *base != receiver {
                    return None;
                }
                Some(Projection {
                    destination: ordinal(*key)?,
                    source: ordinal(*field)?,
                })
            })
        };
        while let Some(item) = pending.next_piece(&mut visits, part).map_err(|e| match e {
            proverb_typed::place::SequenceError::Invalid => {
                "invalid initializer, field or receiver"
            }
            proverb_typed::place::SequenceError::Exhausted => {
                "initializer sequence exceeds the placement limit"
            }
        })? {
            result.push(item);
        }
        Ok(result)
    }
}

fn generated_field(out: &Expansion, handle: u32) -> Option<(u32, u32)> {
    let application = |h: u32| out.applications.get(h.checked_sub(out.inputs)? as usize);
    let Application::RecordField { view, ordinal, .. } = application(handle)? else {
        return None;
    };
    let Application::RecordView { record, len, .. } = application(*view)? else {
        return None;
    };
    (*record < *view && ordinal < len && view.checked_add(1)?.checked_add(*ordinal)? == handle)
        .then_some((*record, *ordinal))
}

fn constructor(output: &Expansion, handle: u32) -> Option<(usize, &[u32])> {
    graph_constructor(output.inputs, &output.applications, handle)
}

pub(super) fn graph_constructor(
    inputs: u32,
    graph: &[Application],
    handle: u32,
) -> Option<(usize, &[u32])> {
    let index = handle.checked_sub(inputs)? as usize;
    let Application::Quote { template, splices } = graph.get(index)? else {
        return None;
    };
    if splices.iter().any(|&operand| operand >= handle) {
        return None;
    }
    Some((*template as usize, splices))
}
