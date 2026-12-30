//! Carry a diagnostic identifier through the ordinary checked assertion.
//! Only the test runner uses this calling convention. No source text,
//! offsets or diagnostic logic belong to an executable's IR.

use super::{Cx, Instance, body::Lowered, ty::RTy};
use crate::ir::*;

pub const ASSERT: &str = "std::ops::assert";
const PARAMETER: &str = "$test.assert.site";
const TAG: u64 = 1 << 63;

/// The temporary receiving the result identifies a direct call within
/// its declaration. Generic instances of one call share its location.
/// Resolve against the current source only on failure. A collision has
/// no effect on the verdict and the driver omits ambiguous locations.
pub fn site(owner: &str, local: &str) -> u64 {
    let mut key = blake3::Hasher::new();
    key.update(owner.as_bytes());
    key.update(&[0]);
    key.update(local.as_bytes());
    u64::from_le_bytes(key.finalize().as_bytes()[..8].try_into().unwrap()) | TAG
}

pub fn is_site(payload: u64) -> bool {
    payload & TAG != 0
}

/// Retrieve the additional diagnostic argument at a real abort.
pub fn parameter(f: &Function) -> Option<LocalId> {
    let last = f.params.last()?.local;
    (f.name == ASSERT && f.locals[last.0].name == PARAMETER).then_some(last)
}

/// Lowering has already evaluated all operands. Keep the call and the
/// entire assertion body, including every check, intact. Its contract
/// prevents taking its address directly (core.check.fn-address).
pub(super) fn instrument(cx: &Cx<'_>, inst: &Instance, body: &mut Lowered) {
    let slots = &mut body.slots;
    let f = &mut body.function;
    if inst.name != ASSERT && !slots.callees.iter().any(|c| c.name == ASSERT) {
        return;
    }
    if !cx
        .signature(ASSERT)
        .is_some_and(|s| !s.gives.is_empty() && !s.c_abi)
    {
        return;
    }
    if f.name == ASSERT {
        let local = LocalId(f.locals.len());
        let ty = TypeId(slots.types.len());
        slots.types.push(RTy::int(64, false));
        f.locals.push(Local {
            name: PARAMETER.into(),
            ty,
        });
        f.params.push(Param {
            local,
            mode: Mode::Value,
            limits: None,
            apart: true,
        });
    }
    for stmt in &mut f.statements {
        if let Stmt::Assign(place, Value::Call(id, args)) = stmt
            && slots.callees.get(*id).is_some_and(|c| c.name == ASSERT)
        {
            let payload = place
                .as_local()
                .map_or(0, |x| site(&inst.name, &f.locals[x.0].name));
            args.push(Arg::Value(Operand::Integer {
                bits: 64,
                signed: false,
                value: IntegerValue::Unsigned(payload.into()),
            }));
        }
    }
}
