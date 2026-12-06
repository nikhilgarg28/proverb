//! Payload binders and selected-constructor equations from the real declaration.
//! Neither source metadata nor a candidate certificate chooses the arm facts.
use super::*;
use crate::{Arm, Place, Program};
use std::borrow::Cow;

/// The model of a borrowed place is observed at the dispatch. This read
/// introduces neither a runtime copy nor a payload place in the arm.
pub(super) enum Subject<'a> {
    Value(&'a Operand),
    Place(crate::CaseAccess, &'a Place),
}
impl<'a> Subject<'a> {
    pub(super) fn arm_move(&self, arm: &Arm) -> Option<Operand> {
        match self {
            Self::Place(crate::CaseAccess::MoveBound, place) if !arm.binds.is_empty() => {
                Some(Operand::Move((*place).clone()))
            }
            _ => None,
        }
    }
    pub(super) fn observation(&self) -> Cow<'a, Operand> {
        match self {
            Self::Value(o) => Cow::Borrowed(o),
            Self::Place(_, p) => Cow::Owned(Operand::Copy((*p).clone())),
        }
    }

    pub(super) fn open_payloads(
        &self,
        locals: &mut Locals,
        arm: &Arm,
    ) -> Result<Option<std::sync::Arc<str>>> {
        let Self::Place(crate::CaseAccess::Borrow(crate::Mode::Mut), Place::Loc(parent)) = self
        else {
            return Ok(None);
        };
        if arm.binds.is_empty() {
            return Ok(None);
        }
        let local = locals
            .get_mut(parent)
            .ok_or("typed enum match: missing parent")?;
        let original = std::mem::replace(&mut local.origin, LocalOrigin::Binding);
        let count = arm.binds.len();
        local.value = None;
        local.origin = LocalOrigin::OpenEnum(Box::new(OpenEnum {
            original,
            variant: arm.variant.as_str().into(),
            fields: vec![None; count],
            remaining: count,
        }));
        Ok(Some(parent.as_str().into()))
    }

    pub(super) fn payload_origin(
        &self,
        parent: Option<&std::sync::Arc<str>>,
        field: usize,
    ) -> LocalOrigin {
        if let Some(parent) = parent {
            LocalOrigin::EnumPayload {
                parent: parent.clone(),
                field,
            }
        } else if matches!(self, Self::Place(crate::CaseAccess::ShareBound, _)) {
            LocalOrigin::SharedHold
        } else {
            LocalOrigin::Binding
        }
    }
}

pub(super) struct Branch<'a> {
    pub index: usize,
    pub arm: &'a Arm,
    pub types: Vec<Ty>,
    pub domains: Vec<Term>,
    pub equation: Term,
}

pub(super) fn derive<'a>(
    program: &Program,
    models: &Models,
    ty: &Ty,
    value: &Term,
    arms: &'a [Arm],
    subject: &Subject<'_>,
) -> Result<Vec<Branch<'a>>> {
    let (shape, variants) = crate::runtime_model::enum_model(program, models, ty)?;
    let tags = arms
        .iter()
        .map(|arm| &arm.variant)
        .collect::<std::collections::BTreeSet<_>>();
    if arms.len() != shape.variants.len() || tags.len() != arms.len() {
        return Err("typed enum match: every declared variant must occur exactly once".into());
    }
    shape
        .variants
        .into_iter()
        .zip(variants)
        .map(|((tag, types), fields)| {
            let (index, arm) = arms
                .iter()
                .enumerate()
                .find(|(_, arm)| arm.variant == tag)
                .ok_or("typed enum match: missing declared variant")?;
            let expected_names = match subject {
                Subject::Place(crate::CaseAccess::Borrow(crate::Mode::Mut), Place::Loc(_))
                    if !arm.binds.is_empty() =>
                {
                    fields.len()
                }
                Subject::Place(crate::CaseAccess::Borrow(_), _) => 0,
                Subject::Place(crate::CaseAccess::MoveBound | crate::CaseAccess::ShareBound, _)
                    if arm.binds.is_empty() =>
                {
                    0
                }
                _ => fields.len(),
            };
            if arm.binds.len() != expected_names
                || arm
                    .binds
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    != arm.binds.len()
            {
                return Err(
                    "typed enum match: payload bindings do not match the declared fields".into(),
                );
            }
            let count = u32::try_from(fields.len())
                .map_err(|_| "typed enum match: too many payload fields")?;
            let domains = fields
                .iter()
                .enumerate()
                .map(|(index, field)| crate::runtime_model::shift(field, index as u32, 0))
                .collect::<Result<Vec<_>>>()?;
            let models = models
                .iter()
                .map(|(name, model)| {
                    Ok((name.clone(), crate::runtime_model::shift(model, count, 0)?))
                })
                .collect::<Result<Models>>()?;
            let values = (0..count)
                .map(|index| Term::Bound {
                    index: count - 1 - index,
                })
                .collect::<Vec<_>>();
            let constructed =
                crate::runtime_model::variant_value(program, &models, ty, &tag, &values)?;
            let model = crate::runtime_model::model_type(Some(program), &models, ty)?;
            let equation = [
                model,
                crate::runtime_model::shift(value, count, 0)?,
                constructed,
            ]
            .into_iter()
            .fold(
                Term::Constant {
                    name: "Eq".into(),
                    levels: vec![1],
                },
                app,
            );
            Ok(Branch {
                index,
                arm,
                types,
                domains,
                equation,
            })
        })
        .collect()
}
