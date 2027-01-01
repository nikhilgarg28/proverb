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
        RTyKind::Named { name, args, .. } if cx.rust.is_some_and(|r| r.types.contains(&**name)) => {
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
        if i >= values && !rt.is_runtime() {
            continue;
        }
        let local = fx.new_local(x, rt);
        params.push(Param {
            mode: super::super::link::mode(*mode),
            ..by_value(local)
        });
        if i < values && *mode != CMode::Val && cx.descriptor(t)? {
            // where a slice is and its length, which Rust reads from a place
            let held = fx.temp(rt);
            let slice = Value::Use(Operand::Read(Place::local(local)));
            fx.emit(Stmt::Assign(Place::local(held), slice));
            passed.push(fx.address(Place::local(held)));
        } else if i < values {
            passed.push(fx.address(Place::local(local)));
        }
    }
    let (arguments, chosen) = cx.instance_at(&inst.types, &inst.evidence)?;
    let mut own = vec![];
    self::arguments(cx, &arguments, &mut own);
    for t in &own {
        passed.push(fx.rust_drop(&runtime_type_of(&inst.types, cx, t)?, t)?);
    }
    for one in &implemented(cx, &inst.evidence, &own)? {
        for (function, _) in uses(cx, &one.name) {
            let known = (&one.evidence, &inst.evidence[..]);
            passed.push(fx.rust_use(function, &one.types, known)?);
        }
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

/// The functions by which Rust uses an implementation of one of its traits.
fn uses<'p>(cx: &Cx<'p>, name: &str) -> &'p [(String, usize)] {
    let known = cx.rust.and_then(|rust| rust.traits.get(name));
    known.map_or(&[], |all| all)
}

/// That a type of the program implements one of Rust's traits.
struct Implemented {
    /// Its position in `own`.
    at: usize,
    /// The trait.
    name: String,
    /// The type, the type arguments of the trait, and its associated types.
    types: Vec<Ty>,
    /// What follows the type, for Rust.
    arguments: Vec<RustArgument>,
    evidence: c::Ev,
}

/// The evidence in `all`, at any depth, that the type `t` has a trait.
fn evidence_of(cx: &Cx<'_>, all: &[c::Ev], name: &str, t: &Ty) -> Result<Option<c::Ev>> {
    for e in all {
        let c::Ev::Impl { reqs, .. } = e else {
            continue;
        };
        if let Some((of, s, evs)) = cx.named_impl(e)
            && of.r#trait.as_str() == name
            && cx.rty(&cx.close_ev(&of.ty, &s, &evs, &of.type_params, &[]))? == cx.rty(t)?
        {
            return Ok(Some(e.clone()));
        }
        if let Some(found) = evidence_of(cx, reqs, name, t)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// What the types in `own` implement of Rust's traits, as the evidence says it
/// for the bounds of a call.
fn implemented(cx: &Cx<'_>, evidence: &[c::Ev], own: &[RTy]) -> Result<Vec<Implemented>> {
    let mut found: Vec<Implemented> = vec![];
    let mut left: Vec<&c::Ev> = evidence.iter().rev().collect();
    while let Some(e) = left.pop() {
        let c::Ev::Impl { reqs, .. } = e else {
            continue;
        };
        // that for a Rust type may rest on that for a type of the program
        left.extend(reqs.iter().rev());
        let Some((of, s, evs)) = cx.named_impl(e) else {
            continue;
        };
        let name = of.r#trait.to_string();
        if !cx.rust.is_some_and(|rust| rust.traits.contains_key(&name)) {
            continue;
        }
        let t = cx.close_ev(&of.ty, &s, &evs, &of.type_params, &[]);
        let rt = cx.rty(&t)?;
        let Some(at) = own.iter().position(|o| *o == rt) else {
            continue;
        };
        let mut types = vec![t];
        let mut decided: Vec<_> = of.assoc_tys.iter().collect();
        decided.sort_by_key(|(name, _)| name.to_string());
        for t in of.args.iter().chain(decided.into_iter().map(|(_, t)| t)) {
            types.push(cx.close_ev(t, &s, &evs, &of.type_params, &[]));
        }
        let given = (types[1..].iter().map(|t| cx.rty(t))).collect::<Result<Vec<_>>>()?;
        let mut all = own.to_vec();
        let arguments = self::arguments(cx, &given, &mut all);
        if all.len() != own.len() {
            return Err(unsupported("a closure of a type that only its trait names"));
        }
        let same =
            |one: &Implemented| one.at == at && one.name == name && one.arguments == arguments;
        if !found.iter().any(same) {
            found.push(Implemented {
                at,
                name,
                types,
                arguments,
                evidence: e.clone(),
            });
        }
    }
    Ok(found)
}

/// The permissions that every function of Rust has (`rust.permissions`).
const ROOTS: [&str; 5] = [
    "std::heap::Heap",
    "foundation::perm::Abort",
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

    /// The address of a function by which Rust uses what the evidence `e` says
    /// of the program's type, the first of `types`, as one of bytes. What the other
    /// types have is in `all`, the evidence of the call.
    fn rust_use(
        &mut self,
        name: &str,
        types: &[Ty],
        (e, all): (&c::Ev, &[c::Ev]),
    ) -> Result<LocalId> {
        let sig = (self.cx.signature(name))
            .ok_or_else(|| unsupported("a function of the bridge that isn't there"))?;
        let mut evidence = vec![e.clone()];
        // `T: Clone` of a closure that is given a `&Seen<T>`
        let others = sig.type_params.iter().zip(types).skip(1);
        for (bound, t) in others.flat_map(|(q, t)| q.bounds.iter().map(move |b| (b, t))) {
            let found = evidence_of(self.cx, all, &bound.r#trait, t)?;
            evidence.push(found.ok_or_else(|| unsupported("a bound of a type in a closure"))?);
        }
        let (arguments, chosen) = self.cx.instance_at(types, &evidence)?;
        let key = InstanceKey::RustUses {
            name: name.into(),
            arguments,
            chosen,
        };
        let id = self.callee_id(name, types.to_vec(), evidence.to_vec(), key);
        Ok(self.function_for_rust(id))
    }

    /// The address of the place that holds the address of a function.
    fn function_for_rust(&mut self, id: usize) -> LocalId {
        let ty = RTyKind::ExternFn(vec![(Mode::Value, shared::byte_ptr())], RTy::unit());
        let f = self.temp(ty.into());
        self.emit(Stmt::Assign(
            Place::local(f),
            Value::Use(Operand::ForeignFn(id)),
        ));
        self.address(Place::local(f))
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
        let at = self.function_for_rust(id);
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
    let implemented: Vec<_> = (implemented(cx, &inst.evidence, &own)?.into_iter())
        .map(|one| (one.at, one.name, one.arguments))
        .collect();
    let functions = (implemented.iter()).map(|(_, name, _)| uses(cx, name).len());
    let count = 1 + own.len() + functions.sum::<usize>() + values(cx, inst)?;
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
    let names = cx.rust.map_or("", |rust| &rust.names);
    let id = blake3::keyed_hash(&inst.key.symbol(), names.as_bytes()).to_hex();
    let call = RustCall {
        symbol: format!("{function}_{}", &id[..16]),
        function: function.into(),
        arguments: shown,
        own,
        implemented,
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

/// The function by which Rust calls one of the bridge for an implementation
/// that the program has. It gets the address of the place for the result, and
/// that of each parameter, and takes the values out of these.
pub(crate) fn lower_use(cx: &Cx<'_>, inst: &Instance) -> Result<Lowered> {
    let sig = cx
        .signature(&inst.name)
        .ok_or_else(|| unsupported("a function of the bridge that isn't there"))?;
    let all = cx.rust.iter().flat_map(|rust| rust.traits.values());
    let (_, values) = (all.flatten())
        .find(|(name, _)| *name == *inst.name)
        .ok_or_else(|| unsupported("a function of the bridge that isn't listed"))?;
    let s = bind(&sig.type_params, &inst.types)?;
    let evs = c::kernel::evidence_for(&sig.type_params, &inst.evidence);
    let closed = close_sig(cx, &sig, &s, &evs);
    let mut fx = Fx::new(cx, vec![]);
    let out = fx.new_local("out", shared::byte_ptr());
    let mut params = vec![by_value(out)];
    let mut args = vec![];
    for (i, (x, (mode, t))) in closed.params.iter().enumerate() {
        let rt = cx.rty(t)?;
        if i >= *values {
            // Rust has each permission
            continue;
        }
        let p = fx.new_local(x, shared::byte_ptr());
        params.push(by_value(p));
        if !rt.is_runtime() {
            continue;
        }
        let at = Place::local(fx.typed_pointer(p, rt)).deref();
        args.push(match mode {
            CMode::Val => Arg::Value(Operand::Read(at)),
            CMode::Shr => Arg::Shared(at),
            CMode::Mut => Arg::Mutable(at),
        });
    }
    let given = result_rty(cx, &closed.ret)?;
    let callee = fx.callee(&inst.name, inst.types.clone(), inst.evidence.clone())?;
    let done = fx.temp(given);
    fx.emit(Stmt::Assign(Place::local(done), Value::Call(callee, args)));
    if given.is_runtime() && given != RTy::unit() {
        let to = Place::local(fx.typed_pointer(out, given)).deref();
        let value = Value::Use(Operand::Read(Place::local(done)));
        fx.emit(Stmt::Assign(to, value));
    }
    fx.emit(Stmt::Return(Operand::Unit));
    let all = (0..fx.stmts.len()).map(StmtId).collect();
    let body = fx.emit(Stmt::Block(all));
    let result = fx.type_id(RTy::unit());
    Ok(fx.finish(
        format!("{}{}", instance_name(inst), super::super::RUST_USES),
        crate::Linkage::C,
        params,
        result,
        Some(body),
    ))
}
