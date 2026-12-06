//! Rebase syntax references in the private proof plan. Core statement paths,
//! generated branch numbers and runtime operands belong to the lowered body.
use crate::lower::{PatternNames, ProofEvent, ProofSites};

pub(super) fn relocate(plan: &mut ProofSites, old: u32, new: u32, count: u32) -> Option<()> {
    let node = |n: u32| {
        let relative = n.checked_sub(old)?;
        (relative < count)
            .then(|| new.checked_add(relative))
            .flatten()
    };
    let scope = |id: u32| {
        // Zero is the function scope. Nested scopes encode block node + 1.
        if id == 0 {
            Some(0)
        } else {
            node(id - 1)?.checked_add(1)
        }
    };
    let pattern = |names: &mut PatternNames| -> Option<()> {
        match names {
            PatternNames::Cases(names) | PatternNames::NestedCases { names, .. } => {
                for (_, id) in names {
                    *id = node(*id)?;
                }
            }
            PatternNames::ScalarEquality(names) => {
                for id in names {
                    *id = node(*id)?;
                }
            }
        }
        Some(())
    };
    for (_, event) in &mut plan.events {
        use ProofEvent::*;
        match event {
            MatchNames(names) => pattern(names)?,
            Statement(id)
            | CaptureArgument(id)
            | LoopHead(id)
            | LoopExit(id)
            | LoopJump { node: id, .. }
            | Locate(id)
            | EndLocation(id) => *id = node(*id)?,
            CallProofs { proofs, .. } => {
                for id in &mut proofs.arguments {
                    *id = node(*id)?;
                }
            }
            Export {
                statement,
                value,
                target,
            } => {
                *statement = node(*statement)?;
                *value = node(*value)?;
                *target = scope(*target)?;
            }
            Enter { parent, scope: id } => {
                *parent = scope(*parent)?;
                *id = scope(*id)?;
            }
            Leave(id) => *id = scope(*id)?,
            LoopEntry { node: id, owner } => {
                *id = node(*id)?;
                *owner = scope(*owner)?;
            }
            Return | Fork(_) | Arm(..) | EnumArm(..) | Join(_) => (),
        }
    }
    for names in plan.match_names.values_mut() {
        pattern(names)?;
    }
    plan.captures = plan
        .captures
        .iter()
        .copied()
        .map(node)
        .collect::<Option<_>>()?;
    plan.locals = std::mem::take(&mut plan.locals)
        .into_iter()
        .map(|(id, name)| Some((node(id)?, name)))
        .collect::<Option<_>>()?;
    Some(())
}
