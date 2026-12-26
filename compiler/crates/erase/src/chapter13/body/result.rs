//! The results that foreign code gets as a struct (`foreign.result`).
//!
//! Nothing says how an `Option` or a `Result` lies in memory, so an exported
//! function that returns one is called through a function that puts the value
//! into a struct whose layout C knows: a tag of one byte, then the union of the
//! payloads. The struct and the union are ordinary types of the IR, and a
//! backend passes them as it passes any other.

use super::super::link::runtime_type;
use super::*;

pub(crate) const TAG: RTy = RTy::Int {
    bits: 8,
    signed: false,
};

/// Whether foreign code gets a struct for a value of `t`: `t` is an enum such
/// as `Option` ([`c::EnumDecl::is_tagged`]) that is not itself one pointer that
/// may be null (`foreign.value`, `foreign.own.cross`).
fn is_struct(cx: &Cx<'_>, t: &RTy) -> Result<bool> {
    let RTy::Named { name, .. } = t else {
        return Ok(false);
    };
    if !cx.enums.get(name.as_str()).is_some_and(|d| d.is_tagged()) {
        return Ok(false);
    }
    let variants = cx.enum_variants(&runtime_type(t))?;
    Ok(match &variants[..] {
        [(_, a), (_, b)] => match (&a[..], &b[..]) {
            ([], [held]) | ([held], []) => !is_pointer(cx, held),
            _ => true,
        },
        _ => false,
    })
}

/// An address, or an owner that crosses as the pointer it holds.
fn is_pointer(cx: &Cx<'_>, t: &Ty) -> bool {
    let phantom = |name: &str| cx.structs.get(name).is_some_and(|s| s.phantom);
    match t {
        Ty::Ptr { .. } | Ty::ExternFn { .. } => true,
        Ty::Named { name, .. } => cx
            .structs
            .get(name.as_str())
            .is_some_and(|s| s.owns_foreign() || s.owns_object(phantom)),
        _ => false,
    }
}

/// The payloads that C sees, each with the name of its variant: all but `()`.
pub(crate) fn payloads(cx: &Cx<'_>, t: &RTy) -> Result<Vec<(String, RTy)>> {
    let mut out = vec![];
    for (name, held) in cx.enum_variants(&runtime_type(t))? {
        for held in &held {
            let held = cx.rty(held)?;
            if held.is_runtime() && held != RTy::unit() {
                out.push((name.clone(), held));
            }
        }
    }
    Ok(out)
}

/// The type in which C sees a payload.
pub(crate) fn seen(cx: &Cx<'_>, held: RTy) -> Result<RTy> {
    Ok(if is_struct(cx, &held)? {
        RTy::CResult(Box::new(held))
    } else {
        held
    })
}

/// Whether foreign code calls a function that converts the result of a
/// function of this signature.
pub(crate) fn converts(cx: &Cx<'_>, sig: &c::FnSig) -> Result<bool> {
    match &sig.ret {
        FnResult::Owned { ty } if sig.c_abi => is_struct(cx, &cx.rty(ty)?),
        _ => Ok(false),
    }
}

/// The function that foreign code calls for the function `name`.
pub(crate) fn instance(
    name: &str,
    types: Vec<Ty>,
    arguments: Vec<RTy>,
    evidence: Vec<c::Ev>,
) -> Instance {
    Instance {
        name: name.into(),
        types,
        key: InstanceKey::CResult {
            name: name.into(),
            arguments,
        },
        evidence,
    }
}

/// Call the function with the same arguments, and convert what it returns.
pub(crate) fn lower(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let sig = cx
        .signature(&inst.name)
        .ok_or_else(|| unsupported("a call of a function the program does not declare"))?;
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, &sig, &s, &evs);
    let mut fx = Fx::new(cx, s);
    fx.params = sig.type_params.clone();
    fx.evs = evs;
    let mut params = vec![];
    for i in 0..closed.params.len() {
        fx.param_of(&sig, &closed, i, &mut params)?;
    }
    let passed = |p: &Param| match p.mode {
        crate::Mode::Value => Arg::Value(Operand::Read(Place::local(p.local))),
        crate::Mode::Shared => Arg::Shared(Place::local(p.local)),
        crate::Mode::Mutable => Arg::Mutable(Place::local(p.local)),
    };
    let args = params.iter().map(passed).collect();
    let result = result_rty(cx, &closed.ret)?;
    let value = fx.temp(result.clone());
    let callee = fx.callee(&inst.name, inst.types.clone(), inst.evidence.clone())?;
    let mut all = vec![fx.emit(Stmt::Assign(Place::local(value), Value::Call(callee, args)))];
    let out = fx.convert(value, &result, &mut all)?;
    all.push(fx.emit(Stmt::Return(Operand::Read(Place::local(out)))));
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(RTy::CResult(Box::new(result)));
    Ok(fx.finish(
        format!("{}{}", instance_name(inst), super::super::C_RESULT),
        crate::Linkage::C,
        params,
        result,
        Some(body),
    ))
}

impl Fx<'_, '_> {
    /// Move the value of the enum `t` into the struct that C sees, by
    /// statements added to `all`. Bytes of the union that the variant doesn't
    /// use stay unset, as they do in C.
    fn convert(&mut self, value: LocalId, t: &RTy, all: &mut Vec<StmtId>) -> Result<LocalId> {
        let out = self.temp(RTy::CResult(Box::new(t.clone())));
        let mut arms = vec![];
        let mut member = 0;
        for (variant, (_, held)) in self.cx.enum_variants(&runtime_type(t))?.iter().enumerate() {
            let tag = Operand::Integer {
                bits: 8,
                signed: false,
                value: IntegerValue::Unsigned(variant as u128),
            };
            let place = Place::local(out);
            let mut arm = vec![self.emit(Stmt::Assign(place.clone().field(0), Value::Use(tag)))];
            let mut binds = vec![];
            for held in held {
                let held = self.rty(held)?;
                if !held.is_runtime() {
                    continue;
                }
                let mut x = self.temp(held.clone());
                binds.push(x);
                if held == RTy::unit() {
                    continue;
                }
                if is_struct(self.cx, &held)? {
                    x = self.convert(x, &held, &mut arm)?;
                }
                let union = self.type_id(RTy::CPayload(Box::new(t.clone()))).0;
                let payload = Value::Enum(union, member, vec![Operand::Read(Place::local(x))]);
                arm.push(self.emit(Stmt::Assign(place.clone().field(1), payload)));
                member += 1;
            }
            arms.push(Arm {
                variant,
                binds,
                body: self.emit(Stmt::Block(arm)),
            });
        }
        let value = Operand::Read(Place::local(value));
        all.push(self.emit(Stmt::Case(value, arms)));
        Ok(out)
    }
}
