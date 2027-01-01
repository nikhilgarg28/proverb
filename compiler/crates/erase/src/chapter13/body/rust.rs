//! Calls of generic Rust functions (`rust.generic`).
//!
//! The bridge to the Rust crates of a program declares them as imports. The
//! Rust side has one C function for each choice of type arguments. No rule of
//! the C ABI says how a value of any type crosses, so that function gets only
//! addresses: first that of the place for the result, then that of each
//! parameter. It moves the values itself, as `ptr::read` and `ptr::write` do.

use super::*;
use crate::{RustArgument, RustCall, RustType};

fn key(name: &str, arguments: Vec<RTy>, chosen: Vec<super::super::ty::Chosen>) -> InstanceKey {
    InstanceKey::Rust {
        name: name.into(),
        arguments,
        chosen,
    }
}

/// The type arguments as Rust sees them, with the types of the program in
/// them, each once.
pub(crate) fn arguments(cx: &Cx<'_>, types: &[RTy], own: &mut Vec<RTy>) -> Vec<RustArgument> {
    // a lifetime has nothing at run time, and the Rust side has `'static` for it
    let types = types.iter().filter(|t| t.is_runtime());
    types.map(|t| argument(cx, t, own)).collect()
}

fn argument(cx: &Cx<'_>, t: &RTy, own: &mut Vec<RTy>) -> RustArgument {
    match &**t {
        RTyKind::Int { .. }
        | RTyKind::Size { .. }
        | RTyKind::Bool
        | RTyKind::Char
        | RTyKind::Float(_) => return RustArgument::Same(t.to_string()),
        RTyKind::Tuple(parts) if parts.is_empty() => return RustArgument::Same("()".into()),
        RTyKind::Named { name, args } if cx.rust.is_some_and(|r| r.types.contains(&**name)) => {
            return RustArgument::Rust(name.to_string(), arguments(cx, args, own));
        }
        _ => {}
    }
    let at = own.iter().position(|o| o == t).unwrap_or_else(|| {
        own.push(*t);
        own.len() - 1
    });
    RustArgument::Own(at)
}

/// How many parameters it has in Rust.
fn values(cx: &Cx<'_>, inst: &Instance) -> Result<usize> {
    let known = cx.rust.and_then(|rust| rust.functions.get(&*inst.name));
    known
        .copied()
        .ok_or_else(|| unsupported("an import that is not of Rust"))
}

fn by_value(local: LocalId) -> Param {
    Param {
        local,
        mode: Mode::Value,
        limits: None,
        apart: true,
    }
}

/// The instance of the import: it puts its parameters into places and calls
/// the function of Rust with their addresses.
pub(crate) fn lower_call(cx: &Cx<'_>, inst: &Instance, sig: &c::FnSig) -> Result<Lowered> {
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, sig, &s, &evs);
    let mut fx = Fx::new(cx, s);
    fx.params = sig.type_params.clone();
    fx.evs = evs;
    let mut params = vec![];
    let mut passed = vec![];
    let result = result_rty(cx, &closed.ret)?;
    let never = matches!(&closed.ret, FnResult::Owned { ty: Ty::Never });
    let out = fx.temp(result);
    passed.push(fx.address(Place::local(out)));
    // Rust knows nothing of the permissions, which come last
    let values = values(cx, inst)?;
    for (i, (x, (mode, t))) in closed.params.iter().enumerate() {
        let rt = cx.rty(t)?;
        if *mode != CMode::Val && cx.descriptor(t)? {
            return Err(unsupported(
                "a slice behind a reference of a generic Rust function",
            ));
        }
        if i >= values && !rt.is_runtime() {
            continue;
        }
        let local = fx.new_local(x, rt);
        params.push(Param {
            mode: super::super::link::mode(*mode),
            ..by_value(local)
        });
        if i < values {
            passed.push(fx.address(Place::local(local)));
        }
    }
    let (arguments, chosen) = cx.instance_at(&inst.types, &inst.evidence)?;
    let mut own = vec![];
    self::arguments(cx, &arguments, &mut own);
    for t in &own {
        passed.push(fx.rust_drop(&runtime_type_of(&inst.types, cx, t)?, t)?);
    }
    let key = key(&inst.name, arguments, chosen);
    let callee = fx.callee_id(&inst.name, inst.types.clone(), inst.evidence.clone(), key);
    let done = fx.temp(RTy::unit());
    let args = passed
        .into_iter()
        .map(|p| Arg::Value(Operand::Read(Place::local(p))));
    let call = Value::Call(callee, args.collect());
    fx.emit(Stmt::Assign(Place::local(done), call));
    fx.emit(match never {
        true => Stmt::Abort,
        false => Stmt::Return(Operand::Read(Place::local(out))),
    });
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(result);
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::Internal,
        params,
        result,
        Some(body),
    ))
}

/// The permissions that every function of Rust has (`rust.permissions`).
const ROOTS: [&str; 5] = [
    "std::heap::Heap",
    "std::perm::Abort",
    "std::perm::Globals",
    "std::thread::Deadlock",
    "std::thread::Spawn",
];

/// The result of a `drop` that asks only for what Rust has, and gives nothing
/// (`rust.generic.types`). The signature is closed.
pub(super) fn drops(sig: &RuntimeSig) -> Option<&Ty> {
    fn rust_has(t: &Ty) -> bool {
        match t {
            Ty::Tuple { elems, .. } => elems.iter().all(rust_has),
            Ty::Named { name, .. } => ROOTS.contains(&name.as_str()),
            _ => false,
        }
    }
    let FnResult::Owned { ty } = &sig.ret else {
        return None;
    };
    let has = partless(ty)
        && (sig.params.iter().skip(1))
            .all(|(_, (mode, t))| partless(t) || *mode == CMode::Shr && rust_has(t));
    has.then_some(ty)
}

impl Cx<'_> {
    /// Whether Rust may lose a value of the closed type `t`.
    fn rust_may_lose(&self, t: &Ty) -> Result<bool> {
        if self.plain(t) {
            return Ok(true);
        }
        let all = |ts: &mut dyn Iterator<Item = &Ty>| -> Result<bool> {
            for t in ts {
                if !self.rust_may_lose(&self.norm(t, &[], &[]))? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = t
        else {
            return match t {
                Ty::Tuple { elems, .. } => all(&mut elems.iter()),
                Ty::Array { elem, .. } => all(&mut std::iter::once(&**elem)),
                _ => Ok(false),
            };
        };
        if let Some(f) = self.drop_fn(t) {
            let Some(sig) = self.signature(f) else {
                return Ok(false);
            };
            let s = bind(&sig.type_params, args)?;
            let evs = c::kernel::evidence_for(&sig.type_params, &evidence.0);
            let closed = close_sig(self, &sig, &s, &evs);
            return Ok(drops_freely(&closed).is_some() || drops(&closed).is_some());
        }
        if let Some(d) = declared(&self.p.structs, name) {
            let fields: Vec<_> = self.struct_fields(t)?.into_iter().map(|f| f.1).collect();
            return Ok(!d.linear && !d.foreign && all(&mut fields.iter())?);
        }
        let Some(d) = declared(&self.p.enums, name) else {
            return Ok(false);
        };
        let variants = self.enum_variants(t)?;
        Ok(!d.linear && !d.union && all(&mut variants.iter().flat_map(|v| &v.1))?)
    }
}

/// The type in `types`, at any depth of arguments of Rust types, whose runtime
/// type is `t`.
fn runtime_type_of(types: &[Ty], cx: &Cx<'_>, t: &RTy) -> Result<Ty> {
    for ty in types {
        if cx.rty(ty).is_ok_and(|ty| ty == *t) {
            return Ok(ty.clone());
        }
        if let Ty::Named { args, .. } = ty
            && let Ok(found) = runtime_type_of(args, cx, t)
        {
            return Ok(found);
        }
    }
    Err(unsupported("a type of the program in a Rust type"))
}

impl Fx<'_, '_> {
    /// The address of a place, as one of bytes.
    fn address(&mut self, place: Place) -> LocalId {
        let rt = self.types[self.locals[place.as_local().expect("a whole local").0].ty.0];
        let typed = self.temp(RTy::ptr(rt));
        self.emit(Stmt::Assign(Place::local(typed), Value::Address(place)));
        let bytes = self.type_id(shared::byte_ptr());
        let out = self.temp(shared::byte_ptr());
        let cast = Value::PointerCast(Operand::Read(Place::local(typed)), bytes);
        self.emit(Stmt::Assign(Place::local(out), cast));
        out
    }

    /// The address of the function by which Rust drops a value of the
    /// program's type `t`, as one of bytes, or null if there is nothing to do.
    fn rust_drop(&mut self, t: &Ty, rt: &RTy) -> Result<LocalId> {
        let out = self.temp(shared::byte_ptr());
        if !self.cx.rust_may_lose(t)? {
            let why = format!("a value of `{rt}` in generic Rust code, which may lose it,");
            return Err(unsupported(&why));
        }
        if !self.cleanup(t)? {
            self.emit(Stmt::Assign(Place::local(out), Value::NullPtr));
            return Ok(out);
        }
        let key = InstanceKey::RustDrop(self.cx.closed_type(t, &[])?);
        let id = self.callee_id(super::super::RUST_DROP, vec![t.clone()], vec![], key);
        let ty = RTyKind::ExternFn(vec![(Mode::Value, shared::byte_ptr())], RTy::unit());
        let f = self.temp(ty.into());
        self.emit(Stmt::Assign(
            Place::local(f),
            Value::Use(Operand::ForeignFn(id)),
        ));
        // the address of the place that holds the function's address
        let at = self.address(Place::local(f));
        self.emit(Stmt::Assign(
            Place::local(out),
            Value::Use(Operand::Read(Place::local(at))),
        ));
        Ok(out)
    }
}

/// The function of Rust for these type arguments.
pub(crate) fn lower_import(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let InstanceKey::Rust { arguments, .. } = &*inst.key else {
        return Err(unsupported("an import that is not of Rust"));
    };
    let mut fx = Fx::new(cx, vec![]);
    let mut own = vec![];
    let shown = self::arguments(cx, arguments, &mut own);
    let count = 1 + own.len() + values(cx, inst)?;
    let params = (0..count)
        .map(|i| by_value(fx.new_local(&format!("p{i}"), shared::byte_ptr())))
        .collect();
    let result = fx.type_id(RTy::unit());
    let own = own
        .iter()
        .map(|t| {
            Ok(RustType {
                name: t.to_string(),
                ty: fx.type_id(*t),
                copy: cx.plain(&super::super::link::runtime_type(t)),
                cell: cx.holds_cell(&super::super::link::runtime_type(t)),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let (_, function) = inst.name.rsplit_once("::").unwrap_or(("", &inst.name));
    let id = blake3::Hash::from_bytes(inst.key.symbol()).to_hex();
    let call = RustCall {
        symbol: format!("{function}_{}", &id[..16]),
        function: function.into(),
        arguments: shown,
        own,
        parameters: count,
    };
    let mut lowered = fx.finish(
        format!("{}{}", instance_name(inst), super::super::RUST),
        crate::Linkage::C,
        params,
        result,
        None,
    );
    lowered.slots.rust = Some(call);
    Ok(lowered)
}

/// The function by which Rust drops a value of a type of the program.
pub(crate) fn lower_drop(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let [t] = &*inst.types else {
        return Err(unsupported("drop glue of other than one type"));
    };
    let mut fx = Fx::new(cx, vec![]);
    let x = fx.new_local("x", shared::byte_ptr());
    let result = fx.type_id(RTy::unit());
    let rt = fx.rty(t)?;
    let p = fx.typed_pointer(x, rt);
    let glue = fx.glue(t)?;
    let u = fx.temp(RTy::unit());
    let call = Value::Call(glue, vec![Arg::Mutable(Place::local(p).deref())]);
    fx.emit(Stmt::Assign(Place::local(u), call));
    fx.emit(Stmt::Return(Operand::Unit));
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    Ok(fx.finish(
        instance_name(inst),
        crate::Linkage::C,
        vec![by_value(x)],
        result,
        Some(body),
    ))
}
