//! Development compilation. A declaration has one shared control-flow body.
//! Its instance adapter owns concrete typed stack slots and supplies pointers
//! to them plus a dictionary of typed operations. No byte-buffer storage,
//! hidden allocation, move flags, or specialization of the shared body.
use super::*;
use c::generics::{
    environment::Environment, runtime, specialize::LayoutBuilder, substitute::Substitution,
};
use proverb_core as c;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
mod tests;

/// Frame-pointer outputs are private to generated layout callbacks.
#[derive(Clone, serde::Serialize)]
pub(super) enum ProjectionOutputs {
    Case(Vec<Vec<usize>>),
    Hold(usize),
}

struct LayoutCallback {
    body: c::Stmt,
    modes: Vec<c::Mode>,
    projected_outputs: Option<ProjectionOutputs>,
}

#[derive(Clone)]
struct Operation {
    roots: Vec<usize>,
    modes: Vec<c::Mode>,
    body: c::Stmt,
    projected_outputs: Option<ProjectionOutputs>,
}
impl Operation {
    fn outputs_address(&self, parameter: usize) -> bool {
        match &self.projected_outputs {
            Some(ProjectionOutputs::Case(arms)) => arms.iter().any(|out| out.contains(&parameter)),
            Some(ProjectionOutputs::Hold(out)) => *out == parameter,
            None => false,
        }
    }
}
#[derive(Clone)]
enum Control {
    Block(Vec<Control>),
    Operation(usize),
    AliasSlot { destination: usize, source: usize },
    RestoreSlot(usize),
    Primitive(c::Stmt),
    If(c::Operand, Box<Control>, Box<Control>),
    Select(String, Vec<Control>),
    Loop(String, Box<Control>),
    Break(String),
    Continue(String),
    Return,
    Unreachable,
    Abort,
    Assert(c::Operand),
}
struct BorrowRecipe {
    pointee: c::Ty,
    capture: String,
    target: c::CallTarget,
    mode: c::Mode,
}

struct Plan {
    identity: runtime::Identity,
    definition: c::FnDecl,
    slots: Vec<(String, c::Ty)>,
    operations: Vec<Operation>,
    borrows: BTreeMap<String, BorrowRecipe>,
    descriptors: BTreeMap<String, String>,
    // Slots rebound by a place hold or a shared case, with their original frame addresses saved in this order.
    projection_slots: Vec<usize>,
    control: Control,
    result: usize,
}
struct Instance {
    plan: usize,
    name: String,
    substitution: Substitution,
}
struct CompiledInstance {
    plan: usize,
    function: usize,
    helpers: Vec<usize>,
    slots: Vec<c::Ty>,
}
struct Builder<'p> {
    env: Environment<'p>,
    layouts: LayoutBuilder<'p>,
    functions: Vec<c::FnDecl>,
    plans: Vec<Plan>,
    instances: Vec<(c::CallTarget, String)>,
    pending: VecDeque<Instance>,
    compiled: Vec<CompiledInstance>,
    helper_cache: FxMap<String, usize>,
}

fn err(s: impl Into<String>) -> Error {
    Error::new(s)
}
fn roots_place(p: &c::Place, out: &mut Vec<String>) {
    if !p.is_static() && !out.iter().any(|n| n == p.root()) {
        out.push(p.root().into());
    }
    match p {
        c::Place::Elem(_, c::Ix::Loc(n)) => {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
        c::Place::Range(_, a, b) => {
            for i in [a, b] {
                if let c::Ix::Loc(n) = i
                    && !out.contains(n)
                {
                    out.push(n.clone());
                }
            }
        }
        _ => {}
    }
}
fn roots_operand(o: &c::Operand, out: &mut Vec<String>) {
    if let c::Operand::Copy(p) | c::Operand::Move(p) = o {
        roots_place(p, out);
    }
}
fn roots_args(args: &[c::Arg], out: &mut Vec<String>) {
    for a in args {
        match a {
            c::Arg::Val(o) => roots_operand(o, out),
            c::Arg::Shr(p) | c::Arg::Mut(p) => roots_place(p, out),
        }
    }
}
fn roots_rval(r: &c::RVal, out: &mut Vec<String>) {
    match r {
        c::RVal::Use(o) | c::RVal::ArrayRepeat(o, _) | c::RVal::Unary(_, o) => {
            roots_operand(o, out)
        }
        c::RVal::EmptyArray(_) => {}
        c::RVal::Prim(_, a, b) => {
            roots_operand(a, out);
            roots_operand(b, out);
        }
        c::RVal::Call(_, args, _, _) | c::RVal::Instance(_, args, _, _) => roots_args(args, out),
        c::RVal::CallPtr(o, args) => {
            roots_operand(o, out);
            roots_args(args, out);
        }
        c::RVal::Struct(_, fs) | c::RVal::Construct(_, fs) => {
            for (_, o) in fs {
                roots_operand(o, out);
            }
        }
        c::RVal::Enum(_, _, os) | c::RVal::Variant(_, _, os) | c::RVal::Array(os) => {
            for o in os {
                roots_operand(o, out);
            }
        }
        c::RVal::Len(p) => roots_place(p, out),
        c::RVal::Deref(n, _) => {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
    }
}
fn scalar(t: &c::Ty) -> bool {
    matches!(
        t,
        c::Ty::Int(_)
            | c::Ty::SInt(_)
            | c::Ty::TargetInt(..)
            | c::Ty::Bool
            | c::Ty::Char
            | c::Ty::Float(_)
            | c::Ty::Unit
    )
}

fn callback_place(p: &c::Place, f: &impl Fn(&str) -> Result<String>) -> Result<c::Place> {
    fn ix(i: &c::Ix, f: &impl Fn(&str) -> Result<String>) -> Result<c::Ix> {
        Ok(match i {
            c::Ix::Loc(n) => c::Ix::Loc(f(n)?),
            _ => i.clone(),
        })
    }
    fn root(r: &c::Root, f: &impl Fn(&str) -> Result<String>) -> Result<c::Root> {
        Ok(match r {
            c::Root::Loc(n) => c::Root::Loc(f(n)?),
            _ => r.clone(),
        })
    }
    Ok(match p {
        c::Place::Loc(n) => c::Place::Loc(f(n)?),
        c::Place::Field(n, k) => c::Place::Field(f(n)?, k.clone()),
        c::Place::Elem(r, i) => c::Place::Elem(root(r, f)?, ix(i, f)?),
        c::Place::Range(r, a, b) => c::Place::Range(root(r, f)?, ix(a, f)?, ix(b, f)?),
        _ => p.clone(),
    })
}

// Canonical local names make a dictionary entry an operation on layouts,
// independent of which statement or declaration requested it.
fn canonical(body: &c::Stmt, names: &[String]) -> Result<(c::Stmt, Vec<c::Mode>)> {
    let rename = |n: &str| {
        names
            .iter()
            .position(|x| x == n)
            .map(|i| format!("r{i}"))
            .ok_or_else(|| err("unknown operation root"))
    };
    fn operand(o: &c::Operand, f: &impl Fn(&str) -> Result<String>) -> Result<c::Operand> {
        Ok(match o {
            // Ownership was checked on the original body. Both operations
            // read identical runtime bytes; the helper creates no new right
            // to use the source again and is never checked as source core.
            c::Operand::Move(p) | c::Operand::Copy(p) => c::Operand::Copy(callback_place(p, f)?),
            _ => o.clone(),
        })
    }
    fn args(as_: &[c::Arg], f: &impl Fn(&str) -> Result<String>) -> Result<Vec<c::Arg>> {
        as_.iter()
            .map(|a| {
                Ok(match a {
                    c::Arg::Val(o) => c::Arg::Val(operand(o, f)?),
                    c::Arg::Shr(p) => c::Arg::Shr(callback_place(p, f)?),
                    c::Arg::Mut(p) => c::Arg::Mut(callback_place(p, f)?),
                })
            })
            .collect()
    }
    let mut modes = vec![c::Mode::Shr; names.len()];
    let mut mutable = |p: &c::Place| {
        if !p.is_static()
            && let Some(i) = names.iter().position(|n| n == p.root())
        {
            modes[i] = c::Mode::Mut;
        }
    };
    let body = match body {
        c::Stmt::HoldCallInstance(alias, target, inputs, needs, gives) => {
            mutable(&c::Place::Loc(alias.clone()));
            for input in inputs {
                if let c::Arg::Mut(place) = input {
                    mutable(place);
                }
            }
            c::Stmt::HoldCallInstance(
                "$held call result".into(),
                target.clone(),
                args(inputs, &rename)?,
                needs.clone(),
                gives.clone(),
            )
        }
        c::Stmt::Hold(dst, c::Mode::Shr, source) => {
            let dst = c::Place::Loc(dst.clone());
            mutable(&dst);
            let view = "$range descriptor".to_owned();
            c::Stmt::Block(vec![
                c::Stmt::Hold(view.clone(), c::Mode::Shr, callback_place(source, &rename)?),
                c::Stmt::Assign(
                    callback_place(&dst, &rename)?,
                    c::RVal::Use(c::Operand::Copy(c::Place::Loc(view.clone()))),
                ),
                c::Stmt::Release(view),
            ])
        }
        c::Stmt::Drop(p) => {
            mutable(p);
            c::Stmt::Drop(callback_place(p, &rename)?)
        }
        c::Stmt::Assign(p, r) => {
            mutable(p);
            if let c::RVal::Call(_, as_, _, _)
            | c::RVal::Instance(_, as_, _, _)
            | c::RVal::CallPtr(_, as_) = r
            {
                for a in as_ {
                    if let c::Arg::Mut(p) = a {
                        mutable(p);
                    }
                }
            }
            let r = match r {
                c::RVal::Use(o) => c::RVal::Use(operand(o, &rename)?),
                c::RVal::Unary(op, o) => c::RVal::Unary(*op, operand(o, &rename)?),
                c::RVal::Prim(n, a, b) => {
                    c::RVal::Prim(n.clone(), operand(a, &rename)?, operand(b, &rename)?)
                }
                c::RVal::Call(n, as_, ls, gs) => {
                    c::RVal::Call(n.clone(), args(as_, &rename)?, ls.clone(), gs.clone())
                }
                c::RVal::Instance(t, as_, ls, gs) => {
                    c::RVal::Instance(t.clone(), args(as_, &rename)?, ls.clone(), gs.clone())
                }
                c::RVal::CallPtr(o, as_) => {
                    c::RVal::CallPtr(operand(o, &rename)?, args(as_, &rename)?)
                }
                c::RVal::Struct(n, fs) => c::RVal::Struct(
                    n.clone(),
                    fs.iter()
                        .map(|(n, o)| Ok((n.clone(), operand(o, &rename)?)))
                        .collect::<Result<_>>()?,
                ),
                c::RVal::Construct(t, fs) => c::RVal::Construct(
                    t.clone(),
                    fs.iter()
                        .map(|(n, o)| Ok((n.clone(), operand(o, &rename)?)))
                        .collect::<Result<_>>()?,
                ),
                c::RVal::Enum(n, v, os) => c::RVal::Enum(
                    n.clone(),
                    v.clone(),
                    os.iter()
                        .map(|o| operand(o, &rename))
                        .collect::<Result<_>>()?,
                ),
                c::RVal::Variant(t, v, os) => c::RVal::Variant(
                    t.clone(),
                    v.clone(),
                    os.iter()
                        .map(|o| operand(o, &rename))
                        .collect::<Result<_>>()?,
                ),
                c::RVal::Array(os) => c::RVal::Array(
                    os.iter()
                        .map(|o| operand(o, &rename))
                        .collect::<Result<_>>()?,
                ),
                c::RVal::EmptyArray(t) => c::RVal::EmptyArray(t.clone()),
                c::RVal::ArrayRepeat(o, n) => c::RVal::ArrayRepeat(operand(o, &rename)?, *n),
                c::RVal::Len(p) => c::RVal::Len(callback_place(p, &rename)?),
                c::RVal::Deref(n, k) => c::RVal::Deref(rename(n)?, k.clone()),
            };
            c::Stmt::Assign(callback_place(p, &rename)?, r)
        }
        _ => return Err(err("unsupported dictionary operation recipe")),
    };
    Ok((body, modes))
}
fn enum_variants(program: &c::Program, ty: &c::Ty) -> Result<Vec<(String, Vec<c::Ty>)>> {
    match ty {
        c::Ty::Bool => Ok(vec![("true".into(), vec![]), ("false".into(), vec![])]),
        c::Ty::Named(n) => Ok(program
            .enum_(n)
            .ok_or_else(|| err("unknown enum"))?
            .variants
            .clone()),
        c::Ty::Apply(n, ts, is) => {
            let d = program
                .generics
                .enums
                .iter()
                .find(|d| d.definition.name == *n)
                .ok_or_else(|| err("unknown generic enum"))?;
            let subst = Substitution {
                types: d
                    .parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(ts.clone())
                    .collect(),
                indices: d.indices.iter().cloned().zip(is.clone()).collect(),
            };
            Ok(d.definition
                .variants
                .iter()
                .map(|(n, ts)| (n.clone(), ts.iter().map(|t| subst.ty(t)).collect()))
                .collect())
        }
        _ => Err(err("enum case requires a structural type")),
    }
}
/// Project the verified shared-lending operations into dictionary recipes.
#[derive(Default)]
struct SharedScopes {
    has_entries: bool,
    tracked: BTreeSet<String>,
    holds: BTreeMap<String, usize>,
    immediate: BTreeSet<String>,
    views: BTreeSet<String>,
    descriptors: BTreeMap<String, String>,
}

fn shared_scope_recipes(
    program: &c::Program,
    body: c::Stmt,
    params: &[c::Param],
) -> Result<(c::Stmt, BTreeMap<String, String>)> {
    fn binding<'a>(
        program: &'a c::Program,
        target: &c::CallTarget,
    ) -> Option<&'a c::GenericFnDecl> {
        let c::CallTarget::Function(name, _, _) = target else {
            return None;
        };
        program
            .generics
            .functions
            .iter()
            .find(|f| f.definition.name == *name)
    }
    fn scan(program: &c::Program, s: &c::Stmt, scopes: &mut SharedScopes) {
        match s {
            c::Stmt::EnterInstance(_, entry, _, held, _) => {
                scopes.has_entries = true;
                if binding(program, entry).is_some_and(|f| {
                    f.definition
                        .intrinsic
                        .is_some_and(c::Intrinsic::lifetime_entry)
                }) {
                    scopes.tracked.insert(held.clone());
                }
            }
            c::Stmt::Hold(name, _, place) => {
                *scopes.holds.entry(name.clone()).or_default() += 1;
                if matches!(place, c::Place::Range(..))
                    || matches!(place, c::Place::Stat(n) if program.static_(n).is_some_and(|s| s.ty == c::Ty::Str))
                {
                    scopes.views.insert(name.clone());
                }
            }
            c::Stmt::HoldCall(name, ..) | c::Stmt::HoldCallInstance(name, ..) => {
                *scopes.holds.entry(name.clone()).or_default() += 1;
            }
            c::Stmt::Block(ss) => {
                for pair in ss.windows(2) {
                    if let [
                        c::Stmt::Hold(name, _, _),
                        c::Stmt::EnterInstance(_, _, _, held, _),
                    ] = pair
                        && name == held
                    {
                        scopes.immediate.insert(name.clone());
                    }
                }
                ss.iter().for_each(|s| scan(program, s, scopes));
                for group in ss.windows(3) {
                    if let [
                        c::Stmt::Hold(parent, c::Mode::Mut, _),
                        c::Stmt::Hold(anchor, c::Mode::Shr, c::Place::Loc(origin)),
                        c::Stmt::EnterInstance(_, entry, _, held, _),
                    ] = group
                        && parent == origin
                        && anchor == held
                        && binding(program, entry).is_some_and(|f| {
                            f.definition.intrinsic == Some(c::Intrinsic::BeginMutableLifetime)
                        })
                    {
                        scopes.tracked.insert(parent.clone());
                        scopes.immediate.insert(parent.clone());
                        if scopes.views.remove(parent) {
                            scopes.views.insert(anchor.clone());
                        }
                    }
                }
            }
            c::Stmt::Loop(_, body) => scan(program, body, scopes),
            c::Stmt::Ite(_, a, b) => {
                scan(program, a, scopes);
                scan(program, b, scopes);
            }
            c::Stmt::CaseE(_, arms) | c::Stmt::CasePlace(_, _, arms) => {
                for arm in arms {
                    scan(program, &arm.body, scopes);
                }
            }
            _ => {}
        }
    }
    fn value_slots<'a>(s: &'a c::Stmt, names: &mut BTreeSet<&'a str>) {
        match s {
            c::Stmt::Var(name, _) | c::Stmt::Enter(name, ..) | c::Stmt::EnterInstance(name, ..) => {
                names.insert(name);
            }
            c::Stmt::Block(ss) => ss.iter().for_each(|s| value_slots(s, names)),
            c::Stmt::Loop(_, body) => value_slots(body, names),
            c::Stmt::Ite(_, a, b) => {
                value_slots(a, names);
                value_slots(b, names);
            }
            c::Stmt::CaseE(_, arms) | c::Stmt::CasePlace(_, _, arms) => {
                for arm in arms {
                    names.extend(arm.binds.iter().map(String::as_str));
                    value_slots(&arm.body, names);
                }
            }
            _ => {}
        }
    }
    fn recipe(
        program: &c::Program,
        s: c::Stmt,
        scopes: &SharedScopes,
        held: &mut BTreeMap<String, c::Place>,
    ) -> Result<c::Stmt> {
        let place = |p: &c::Place, held: &BTreeMap<String, c::Place>| {
            !p.is_static() && held.contains_key(p.root())
        };
        Ok(match s {
            c::Stmt::Block(ss) => c::Stmt::Block(
                ss.into_iter()
                    .map(|s| recipe(program, s, scopes, held))
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::Ite(o, yes, no) => c::Stmt::Ite(
                o,
                Box::new(recipe(program, *yes, scopes, &mut held.clone())?),
                Box::new(recipe(program, *no, scopes, &mut held.clone())?),
            ),
            c::Stmt::Loop(label, body) => c::Stmt::Loop(
                label,
                Box::new(recipe(program, *body, scopes, &mut held.clone())?),
            ),
            c::Stmt::CaseE(o, arms) => c::Stmt::CaseE(
                o,
                arms.into_iter()
                    .map(|a| {
                        Ok(c::Arm {
                            body: recipe(program, a.body, scopes, &mut held.clone())?,
                            ..a
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::CasePlace(mode, p, arms) => c::Stmt::CasePlace(
                mode,
                p,
                arms.into_iter()
                    .map(|a| {
                        Ok(c::Arm {
                            body: recipe(program, a.body, scopes, &mut held.clone())?,
                            ..a
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::Hold(name, mode, p) if scopes.tracked.contains(&name) => {
                let p = if let c::Place::Loc(root) = &p {
                    held.get(root).cloned().unwrap_or(p)
                } else {
                    p
                };
                if let Some(capture) = scopes.descriptors.get(&name) {
                    held.insert(name.clone(), c::Place::Loc(capture.clone()));
                    // Compute the descriptor at the hold, before its indices
                    // can change. The adapter's slot outlives this operation.
                    c::Stmt::Hold(name, mode, p)
                } else {
                    if matches!(&p, c::Place::Elem(..)) && !scopes.immediate.contains(&name) {
                        return Err(err(
                            "a generic indexed lend needs entry directly after the hold",
                        ));
                    }
                    held.insert(name, p);
                    c::Stmt::Skip
                }
            }
            c::Stmt::Release(name) if held.remove(&name).is_some() => c::Stmt::Skip,
            c::Stmt::EnterInstance(result, enter, exit, name, _) => {
                c::generics::calls::check_scope_pair(program, &enter, &exit).map_err(err)?;
                let definition = binding(program, &enter)
                    .ok_or_else(|| err("dictionary scope has no entry declaration"))?;
                let c::CallTarget::Function(_, types, indices) = &enter else {
                    unreachable!()
                };
                let signature = Substitution {
                    types: definition
                        .parameters
                        .iter()
                        .map(|p| p.name.clone())
                        .zip(types.iter().cloned())
                        .collect(),
                    indices: definition
                        .definition
                        .lparams
                        .iter()
                        .cloned()
                        .zip(indices.iter().cloned())
                        .collect(),
                }
                .signature(&definition.definition);
                let original = if signature
                    .intrinsic
                    .is_some_and(c::Intrinsic::lifetime_entry)
                {
                    held.get(&name)
                        .cloned()
                        .ok_or_else(|| err("dictionary scope entry requires an original place"))?
                } else if definition.definition.body.is_some() {
                    c::Place::Loc(name.clone())
                } else {
                    return Err(err(
                        "dictionary scope entry requires a checked body or lifetime binding",
                    ));
                };
                let mut entry = Vec::new();
                if let Some(capture) = scopes.descriptors.get(&name) {
                    entry.push(c::Stmt::Var(
                        capture.clone(),
                        signature.params[0].ty.clone(),
                    ));
                }
                entry.extend([
                    c::Stmt::Var(result.clone(), signature.ret),
                    c::Stmt::Assign(
                        c::Place::Loc(result),
                        c::RVal::Instance(enter, vec![c::Arg::Shr(original)], vec![], vec![]),
                    ),
                ]);
                c::Stmt::Block(entry)
            }
            c::Stmt::Assign(dst, c::RVal::Instance(target, args, _, _))
                if matches!(args.as_slice(), [c::Arg::Shr(p)] if place(p, held))
                    && binding(program, &target).is_some_and(|f| {
                        f.definition
                            .intrinsic
                            .is_some_and(c::Intrinsic::lifetime_exit)
                    }) =>
            {
                // The validated exit consumes only the erased capability.
                c::Stmt::Assign(dst, c::RVal::Use(c::Operand::Unit))
            }
            other => other,
        })
    }
    let mut scopes = SharedScopes::default();
    scan(program, &body, &mut scopes);
    if !scopes.has_entries {
        return Ok((body, scopes.descriptors));
    }
    // A hold name denotes one origin for the whole template. In particular
    // branch-local rebindings cannot silently select an older place.
    if scopes
        .tracked
        .iter()
        .any(|name| scopes.holds.get(name) != Some(&1))
    {
        return Err(err("a generic shared scope requires a unique held place"));
    }
    let mut views = scopes.tracked.intersection(&scopes.views).peekable();
    if views.peek().is_some() {
        let mut occupied: BTreeSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        occupied.extend(scopes.holds.keys().map(String::as_str));
        value_slots(&body, &mut occupied);
        for (i, name) in views.enumerate() {
            let mut capture = format!("$lending descriptor {i}");
            while occupied.contains(capture.as_str()) {
                capture.push('_');
            }
            scopes.descriptors.insert(name.clone(), capture);
        }
    }
    let body = recipe(program, body, &scopes, &mut BTreeMap::new())?;
    Ok((body, scopes.descriptors))
}

impl Plan {
    fn new(
        program: &c::Program,
        identity: runtime::Identity,
        f: c::FnDecl,
        result_name: String,
    ) -> Result<Self> {
        let mut plan = Self {
            identity,
            slots: f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect(),
            definition: f,
            operations: vec![],
            borrows: BTreeMap::new(),
            descriptors: BTreeMap::new(),
            control: Control::Return,
            projection_slots: Vec::new(),
            result: 0,
        };
        let body = plan
            .definition
            .body
            .clone()
            .ok_or_else(|| err("generic template has no body"))?;
        let (body, descriptors) = shared_scope_recipes(program, body, &plan.definition.params)?;
        plan.descriptors = descriptors;
        fn slots(program: &c::Program, p: &mut Plan, s: &c::Stmt) -> Result<()> {
            match s {
                c::Stmt::Var(n, t) => {
                    if *t == c::Ty::Named("_".into()) {
                        return Err(err(
                            "dictionary inference slots require an inferred core type",
                        ));
                    }
                    if p.borrows.values().any(|borrow| borrow.capture == *n) {
                        return Err(err("a value slot collides with a shared accessor capture"));
                    }
                    if let Some((_, previous)) = p.slots.iter().find(|(old, _)| old == n) {
                        // Core admission forbids overlapping declarations and
                        // checks every drop/access before End. Equal source
                        // types can reuse the instance adapter's physical slot
                        // across disjoint lifetimes, including loop iterations.
                        // Equal layouts alone do not establish that identity.
                        if previous == t {
                            return Ok(());
                        }
                        return Err(err(
                            "dictionary locals with different types need distinct slot identities",
                        ));
                    }
                    p.slots.push((n.clone(), t.clone()));
                }
                c::Stmt::Block(ss) => {
                    for s in ss {
                        slots(program, p, s)?;
                    }
                }
                c::Stmt::Ite(_, a, b) => {
                    slots(program, p, a)?;
                    slots(program, p, b)?;
                }
                c::Stmt::Loop(_, b) => slots(program, p, b)?,
                c::Stmt::Hold(
                    name,
                    _,
                    source @ (c::Place::Loc(_)
                    | c::Place::Field(..)
                    | c::Place::Elem(c::Root::Loc(_), _)),
                ) if !p.descriptors.contains_key(name) => {
                    let ty = p.operand_type(program, &c::Operand::Copy(source.clone()))?;
                    slots(program, p, &c::Stmt::Var(name.clone(), ty))?;
                    p.mark_projection(name);
                }
                c::Stmt::HoldCallInstance(name, target, _, _, _) => {
                    let c::CallTarget::Function(function, types, indices) = target else {
                        return Err(err("dictionary shared accessor requires a free binding"));
                    };
                    let declaration = program
                        .generics
                        .functions
                        .iter()
                        .find(|f| f.definition.name == *function)
                        .ok_or_else(|| err("unknown dictionary accessor"))?;
                    let substitution = Substitution {
                        types: declaration
                            .parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(types.iter().cloned())
                            .collect(),
                        indices: declaration
                            .definition
                            .lparams
                            .iter()
                            .cloned()
                            .zip(indices.iter().cloned())
                            .collect(),
                    };
                    let definition = &declaration.definition;
                    if definition.ret_mode != c::Mode::Val
                        && definition.body.is_some()
                        && definition.intrinsic.is_none()
                    {
                        slots(
                            program,
                            p,
                            &c::Stmt::Var(name.clone(), substitution.ty(&definition.ret)),
                        )?;
                        p.mark_projection(name);
                        return Ok(());
                    }
                    let mode = definition
                        .intrinsic
                        .and_then(c::Intrinsic::lifetime_accessor)
                        .ok_or_else(|| err("unsupported dictionary accessor binding"))?;
                    let captured = substitution.ty(&declaration.definition.params[0].ty);
                    let capture = format!("$shared accessor receiver {}", p.borrows.len());
                    if p.slots.iter().any(|(name, _)| *name == capture) {
                        return Err(err("a shared accessor capture collides with a value slot"));
                    }
                    let recipe = BorrowRecipe {
                        pointee: substitution.ty(&declaration.definition.ret),
                        capture: capture.clone(),
                        target: target.clone(),
                        mode,
                    };
                    if p.borrows.insert(name.clone(), recipe).is_some() {
                        return Err(err("shared accessors require distinct dictionary names"));
                    }
                    p.slots.push((capture, captured));
                }
                c::Stmt::CasePlace(c::CaseAccess::Borrow(c::Mode::Shr | c::Mode::Val), _, arms) => {
                    for arm in arms {
                        slots(program, p, &arm.body)?;
                    }
                }
                c::Stmt::CaseE(_, arms)
                | c::Stmt::CasePlace(
                    c::CaseAccess::MoveBound
                    | c::CaseAccess::ShareBound
                    | c::CaseAccess::Borrow(c::Mode::Mut),
                    _,
                    arms,
                ) => {
                    let ty = match s {
                        c::Stmt::CaseE(o, _) => p.operand_type(program, o)?,
                        c::Stmt::CasePlace(_, place, _) => {
                            p.operand_type(program, &c::Operand::Copy(place.clone()))?
                        }
                        _ => unreachable!(),
                    };
                    let variants = enum_variants(program, &ty)?;
                    for a in arms {
                        let payload = variants
                            .iter()
                            .find(|(n, _)| n == &a.variant)
                            .ok_or_else(|| err("unknown enum arm"))?;
                        if (matches!(s, c::Stmt::CaseE(..)) || !a.binds.is_empty())
                            && payload.1.len() != a.binds.len()
                        {
                            return Err(err("wrong enum binder count"));
                        }
                        for (n, t) in a.binds.iter().zip(&payload.1) {
                            slots(program, p, &c::Stmt::Var(n.clone(), t.clone()))?;
                            if matches!(
                                s,
                                c::Stmt::CasePlace(
                                    c::CaseAccess::ShareBound | c::CaseAccess::Borrow(c::Mode::Mut),
                                    ..
                                )
                            ) {
                                p.mark_projection(n);
                            }
                        }
                        slots(program, p, &a.body)?;
                    }
                }
                _ => {}
            }
            Ok(())
        }
        slots(program, &mut plan, &body)?;
        if plan
            .borrows
            .keys()
            .any(|name| plan.slots.iter().any(|(slot, _)| slot == name))
        {
            return Err(err("a dictionary accessor name also names a value slot"));
        }
        plan.result = plan.slots.len();
        let result_type = if plan.definition.ret_mode != c::Mode::Val {
            c::Ty::Ptr(Box::new(c::Ty::Unit))
        } else {
            plan.definition.ret.clone()
        };
        plan.slots.push((result_name, result_type));
        plan.control = plan.control(&body)?;
        // Instances clone only the signature, never the shared source body.
        plan.definition.body = None;
        Ok(plan)
    }
    fn mark_projection(&mut self, name: &str) {
        let slot = self
            .slots
            .iter()
            .position(|(n, _)| n == name)
            .expect("projection slot was declared");
        if !self.projection_slots.contains(&slot) {
            self.projection_slots.push(slot);
        }
    }
    fn operand_type(&self, program: &c::Program, o: &c::Operand) -> Result<c::Ty> {
        let p = match o {
            c::Operand::Copy(p) | c::Operand::Move(p) => p,
            c::Operand::Bool(_) => return Ok(c::Ty::Bool),
            c::Operand::Char(_) => return Ok(c::Ty::Char),
            _ => return Err(err("case operand has no enum place")),
        };
        let ty = self
            .slots
            .iter()
            .find(|(n, _)| n == p.root())
            .map(|(_, t)| t.clone())
            .or_else(|| self.borrows.get(p.root()).map(|b| b.pointee.clone()))
            .ok_or_else(|| err("unknown enum slot"))?;
        match p {
            c::Place::Loc(_) => Ok(ty),
            c::Place::Elem(c::Root::Loc(_), _) => match ty {
                c::Ty::Array(item, _) | c::Ty::Slice(item) => Ok(*item),
                _ => Err(err("element hold requires an array or slice")),
            },
            c::Place::Field(_, field) => {
                let (fields, subst) = match &ty {
                    c::Ty::Named(n) => (
                        program
                            .struct_(n)
                            .ok_or_else(|| err("unknown struct"))?
                            .fields
                            .as_slice(),
                        Substitution::default(),
                    ),
                    c::Ty::Apply(n, ts, is) => {
                        let d = program
                            .generics
                            .structs
                            .iter()
                            .find(|d| d.definition.name == *n)
                            .ok_or_else(|| err("unknown generic struct"))?;
                        (
                            &d.definition.fields[..],
                            Substitution {
                                types: d
                                    .parameters
                                    .iter()
                                    .map(|p| p.name.clone())
                                    .zip(ts.clone())
                                    .collect(),
                                indices: d.indices.iter().cloned().zip(is.clone()).collect(),
                            },
                        )
                    }
                    _ => return Err(err("enum projection requires a structural receiver")),
                };
                fields
                    .iter()
                    .find(|(n, _)| n == field)
                    .map(|(_, t)| subst.ty(t))
                    .ok_or_else(|| err("unknown enum field"))
            }
            _ => Err(err("enum case requires a local or field")),
        }
    }
    fn operation(&mut self, body: c::Stmt, roots: Vec<String>) -> Result<Control> {
        let simple_operand = |o: &c::Operand| {
            matches!(
                o,
                c::Operand::Copy(c::Place::Loc(_))
                    | c::Operand::Move(c::Place::Loc(_))
                    | c::Operand::Nat(_)
                    | c::Operand::Integer(..)
                    | c::Operand::TargetInteger(..)
                    | c::Operand::Bool(_)
                    | c::Operand::Unit
            )
        };
        if roots.iter().all(|n| {
            self.slots
                .iter()
                .find(|(s, _)| s == n)
                .is_some_and(|(_, t)| scalar(t))
        }) && matches!(&body,c::Stmt::Assign(c::Place::Loc(_),r) if match r {c::RVal::Use(o)=>simple_operand(o),c::RVal::Prim(_,a,b)=>simple_operand(a)&&simple_operand(b),_=>false})
        {
            return Ok(Control::Primitive(body));
        }
        self.layout_operation(&roots, |names| {
            let (body, modes) = canonical(&body, names)?;
            Ok(LayoutCallback {
                body,
                modes,
                projected_outputs: None,
            })
        })
    }

    // A source accessor has no value slot. All callbacks reopen its captured
    // reference, including callbacks that produce a subplace address.
    fn layout_operation(
        &mut self,
        roots: &[String],
        build: impl FnOnce(&[String]) -> Result<LayoutCallback>,
    ) -> Result<Control> {
        let mut inputs = Vec::new();
        let mut borrows = Vec::new();
        for root in roots {
            let input = if let Some(borrow) = self.borrows.get(root) {
                borrows.push((root, borrow));
                &borrow.capture
            } else {
                root
            };
            if !inputs.contains(input) {
                inputs.push(input.clone());
            }
        }
        let ordinary = inputs.len();
        let mut names = inputs.clone();
        names.extend(borrows.iter().map(|(root, _)| (*root).clone()));
        let LayoutCallback {
            mut body,
            mut modes,
            projected_outputs,
        } = build(&names)?;
        modes.truncate(ordinary);
        if !borrows.is_empty() {
            let mut holds = Vec::new();
            let mut releases = Vec::new();
            for (i, (_, borrow)) in borrows.iter().enumerate() {
                let index = inputs
                    .iter()
                    .position(|name| *name == borrow.capture)
                    .ok_or_else(|| {
                        err("dictionary shared accessor lacks its captured reference")
                    })?;
                let alias = format!("r{}", ordinary + i);
                let reference = c::Place::Loc(format!("r{index}"));
                let arg = if borrow.mode == c::Mode::Mut {
                    modes[index] = c::Mode::Mut;
                    c::Arg::Mut(reference)
                } else {
                    c::Arg::Val(c::Operand::Copy(reference))
                };
                holds.push(c::Stmt::HoldCallInstance(
                    alias.clone(),
                    borrow.target.clone(),
                    vec![arg],
                    vec![],
                    vec![],
                ));
                releases.push(c::Stmt::Release(alias));
            }
            holds.push(body);
            holds.extend(releases.into_iter().rev());
            body = c::Stmt::Block(holds);
        }
        let roots = inputs
            .into_iter()
            .map(|n| {
                self.slots
                    .iter()
                    .position(|(s, _)| *s == n)
                    .ok_or_else(|| err(format!("dictionary operation has unknown slot {n}")))
            })
            .collect::<Result<_>>()?;
        let i = self.operations.len();
        self.operations.push(Operation {
            roots,
            modes,
            body,
            projected_outputs,
        });
        Ok(Control::Operation(i))
    }
    fn control(&mut self, s: &c::Stmt) -> Result<Control> {
        if let c::Stmt::Release(name) = s
            && let Some(home) = self
                .projection_slots
                .iter()
                .position(|&slot| self.slots[slot].0 == *name)
        {
            return Ok(Control::RestoreSlot(home));
        }
        Ok(match s {
            c::Stmt::Block(ss) => {
                Control::Block(ss.iter().map(|s| self.control(s)).collect::<Result<_>>()?)
            }
            c::Stmt::Assign(p, r) => {
                let mut roots = vec![];
                roots_place(p, &mut roots);
                roots_rval(r, &mut roots);
                self.operation(s.clone(), roots)?
            }
            c::Stmt::Drop(p) => {
                let mut roots = vec![];
                roots_place(p, &mut roots);
                self.operation(s.clone(), roots)?
            }
            c::Stmt::Hold(name, c::Mode::Shr, source) if self.descriptors.contains_key(name) => {
                let capture = self.descriptors[name].clone();
                let mut roots = vec![capture.clone()];
                roots_place(source, &mut roots);
                self.operation(c::Stmt::Hold(capture, c::Mode::Shr, source.clone()), roots)?
            }
            c::Stmt::Hold(
                name,
                mode,
                source @ (c::Place::Loc(_)
                | c::Place::Field(..)
                | c::Place::Elem(c::Root::Loc(_), _)),
            ) => {
                let slot = |name: &str| {
                    self.slots
                        .iter()
                        .position(|(n, _)| n == name)
                        .ok_or_else(|| err(format!("missing dictionary hold slot {name}")))
                };
                if let c::Place::Loc(parent) = source
                    && !self.borrows.contains_key(parent)
                {
                    return Ok(Control::AliasSlot {
                        destination: slot(name)?,
                        source: slot(parent)?,
                    });
                }
                let mut inputs = vec![name.clone()];
                roots_place(source, &mut inputs);
                self.layout_operation(&inputs, |names| {
                    let parameter = |n: &str| {
                        names
                            .iter()
                            .position(|name| name == n)
                            .ok_or_else(|| err("unknown hold callback input"))
                    };
                    let place = callback_place(source, &|n| Ok(format!("r{}", parameter(n)?)))?;
                    let mut modes = vec![c::Mode::Shr; names.len()];
                    modes[0] = c::Mode::Mut;
                    modes[parameter(source.root())?] = *mode;
                    Ok(LayoutCallback {
                        body: c::Stmt::Hold("$held place".into(), *mode, place),
                        modes,
                        projected_outputs: Some(ProjectionOutputs::Hold(0)),
                    })
                })?
            }
            c::Stmt::HoldCallInstance(name, _, args, _, _) if !self.borrows.contains_key(name) => {
                let mut roots = vec![name.clone()];
                roots_args(args, &mut roots);
                self.layout_operation(&roots, |names| {
                    let (body, modes) = canonical(s, names)?;
                    Ok(LayoutCallback {
                        body,
                        modes,
                        projected_outputs: Some(ProjectionOutputs::Hold(0)),
                    })
                })?
            }
            c::Stmt::HoldCallInstance(name, _, args, _, _) => {
                let reference = match args.as_slice() {
                    [c::Arg::Val(reference)] => reference.clone(),
                    // Core already holds the receiver exclusively until the
                    // accessor ends. Keep only its runtime pointer descriptor
                    // in the adapter; no extra source reference is produced.
                    [c::Arg::Mut(place)] => c::Operand::Copy(place.clone()),
                    _ => return Err(err("a dictionary accessor takes one reference")),
                };
                let capture = self.borrows[name].capture.clone();
                let mut roots = vec![capture.clone()];
                roots_operand(&reference, &mut roots);
                self.operation(
                    c::Stmt::Assign(c::Place::Loc(capture), c::RVal::Use(reference)),
                    roots,
                )?
            }
            c::Stmt::Release(name) if self.borrows.contains_key(name) => Control::Block(vec![]),
            c::Stmt::ReturnPlace(c::Place::Loc(name), _)
                if self.definition.ret_mode != c::Mode::Val =>
            {
                let source = self
                    .slots
                    .iter()
                    .position(|(n, _)| n == name)
                    .ok_or_else(|| err("unknown returned shared place"))?;
                Control::Block(vec![
                    Control::AliasSlot {
                        destination: self.result,
                        source,
                    },
                    Control::Return,
                ])
            }
            c::Stmt::Ret(o, _) => {
                let p = c::Place::Loc(self.slots[self.result].0.clone());
                let mut roots = vec![p.root().to_string()];
                roots_operand(o, &mut roots);
                Control::Block(vec![
                    self.operation(c::Stmt::Assign(p, c::RVal::Use(o.clone())), roots)?,
                    Control::Return,
                ])
            }
            c::Stmt::Ite(o, a, b)
                if matches!(o, c::Operand::Copy(p) | c::Operand::Move(p)
                if !matches!(p, c::Place::Loc(_)) || self.borrows.contains_key(p.root())) =>
            {
                let temp = format!("$branch condition {}", self.slots.len());
                if self.slots.iter().any(|(name, _)| *name == temp) {
                    return Err(err("dictionary condition slot collision"));
                }
                self.slots.push((temp.clone(), c::Ty::Bool));
                let mut roots = vec![temp.clone()];
                roots_operand(o, &mut roots);
                let place = c::Place::Loc(temp);
                let operation = self.operation(
                    c::Stmt::Assign(place.clone(), c::RVal::Use(o.clone())),
                    roots,
                )?;
                Control::Block(vec![
                    operation,
                    Control::If(
                        c::Operand::Copy(place),
                        Box::new(self.control(a)?),
                        Box::new(self.control(b)?),
                    ),
                ])
            }
            c::Stmt::Ite(o, a, b) => Control::If(
                o.clone(),
                Box::new(self.control(a)?),
                Box::new(self.control(b)?),
            ),
            c::Stmt::CaseE(_, arms) | c::Stmt::CasePlace(_, _, arms) => {
                let tag = format!("$case tag {}", self.slots.len());
                if self.slots.iter().any(|(n, _)| *n == tag) {
                    return Err(err("dictionary case slot collision"));
                }
                self.slots.push((tag.clone(), c::Ty::Int(32)));
                let mut roots = vec![tag.clone()];
                match s {
                    c::Stmt::CaseE(o, _) => roots_operand(o, &mut roots),
                    c::Stmt::CasePlace(_, p, _) => roots_place(p, &mut roots),
                    _ => unreachable!(),
                }
                for a in arms {
                    for n in &a.binds {
                        if !roots.contains(n) {
                            roots.push(n.clone());
                        }
                    }
                }
                let operation = self.layout_operation(&roots, |roots| {
                    // A layout callback extracts only the active payload and writes
                    // a branch ordinal. Each actual branch body is compiled once.
                    let rename = |n: &str| {
                        roots
                            .iter()
                            .position(|r| r == n)
                            .map(|i| format!("r{i}"))
                            .ok_or_else(|| err("missing enum root"))
                    };
                    let read = |o: &c::Operand| -> Result<c::Operand> {
                        Ok(match o {
                            c::Operand::Bool(_) => o.clone(),
                            c::Operand::Copy(p) | c::Operand::Move(p) => {
                                c::Operand::Copy(callback_place(p, &rename)?)
                            }
                            _ => return Err(err("unsupported enum operand")),
                        })
                    };
                    let mut modes = vec![c::Mode::Shr; roots.len()];
                    modes[0] = c::Mode::Mut;
                    let mut recipes = vec![];
                    let mut projected_outputs = matches!(
                        s,
                        c::Stmt::CasePlace(
                            c::CaseAccess::ShareBound | c::CaseAccess::Borrow(c::Mode::Mut),
                            ..
                        )
                    )
                    .then(Vec::new);
                    for (i, a) in arms.iter().enumerate() {
                        let mut body = vec![c::Stmt::Assign(
                            c::Place::Loc("r0".into()),
                            c::RVal::Use(c::Operand::Nat(i as u64)),
                        )];
                        let mut binds = vec![];
                        let mut outputs = Vec::new();
                        for (j, n) in a.binds.iter().enumerate() {
                            let bound = format!("$payload {i} {j}");
                            binds.push(bound.clone());
                            let parameter = roots.iter().position(|r| r == n).unwrap();
                            modes[parameter] = c::Mode::Mut;
                            if projected_outputs.is_some() {
                                outputs.push(parameter);
                            } else {
                                body.push(c::Stmt::Assign(
                                    c::Place::Loc(rename(n)?),
                                    c::RVal::Use(c::Operand::Move(c::Place::Loc(bound))),
                                ));
                            }
                        }
                        if let Some(arms) = &mut projected_outputs {
                            arms.push(outputs);
                        }
                        recipes.push(c::Arm {
                            variant: a.variant.clone(),
                            binds,
                            body: c::Stmt::Block(body),
                        });
                    }
                    let body = match s {
                        c::Stmt::CaseE(o, _) => c::Stmt::CaseE(read(o)?, recipes),
                        c::Stmt::CasePlace(access, p, _) => {
                            // The checked source case determines which callback outputs receive fields.
                            let c::Operand::Copy(place) = read(&c::Operand::Copy(p.clone()))?
                            else {
                                return Err(err("a borrowed case requires an enum place"));
                            };
                            c::Stmt::CasePlace(*access, place, recipes)
                        }
                        _ => unreachable!(),
                    };
                    Ok(LayoutCallback {
                        body,
                        modes,
                        projected_outputs: projected_outputs.map(ProjectionOutputs::Case),
                    })
                })?;
                Control::Block(vec![
                    operation,
                    Control::Select(
                        tag,
                        arms.iter()
                            .map(|a| self.control(&a.body))
                            .collect::<Result<_>>()?,
                    ),
                ])
            }
            c::Stmt::DeedStep(step) => {
                let (destination, args, call) = match step.as_ref() {
                    c::DeedStep::RuntimeReturn(value, ..) => {
                        return self.control(&c::Stmt::Ret(value.clone(), vec![]));
                    }
                    c::DeedStep::RuntimeCall(destination, name, args, ..) => (
                        destination,
                        args,
                        c::RVal::Call(name.clone(), args.clone(), vec![], vec![]),
                    ),
                    c::DeedStep::RuntimeCallInstance(destination, target, args, ..) => (
                        destination,
                        args,
                        c::RVal::Instance(target.clone(), args.clone(), vec![], vec![]),
                    ),
                    _ => return Ok(Control::Block(vec![])),
                };
                let mut roots = vec![];
                roots_place(destination, &mut roots);
                roots_args(args, &mut roots);
                self.operation(c::Stmt::Assign(destination.clone(), call), roots)?
            }
            c::Stmt::Loop(n, b) => Control::Loop(n.clone(), Box::new(self.control(b)?)),
            c::Stmt::Brk(n) => Control::Break(n.clone()),
            c::Stmt::Cont(n) => Control::Continue(n.clone()),
            c::Stmt::EliminateFalse => Control::Unreachable,
            c::Stmt::Abort => Control::Abort,
            c::Stmt::Assert(o) => Control::Assert(o.clone()),
            c::Stmt::Skip
            | c::Stmt::Var(..)
            | c::Stmt::Step(..)
            | c::Stmt::StepInstance(..)
            | c::Stmt::Take(..)
            | c::Stmt::Put(..)
            | c::Stmt::Unpack(..)
            | c::Stmt::Destruct(..)
            | c::Stmt::Pack(..)
            | c::Stmt::End(..)
            | c::Stmt::Prove(..)
            | c::Stmt::Let(..) => Control::Block(vec![]),
            _ => return Err(err(format!("dictionary lowering does not yet cover {s:?}"))),
        })
    }
}
impl<'p> Builder<'p> {
    fn instance(&mut self, target: &c::CallTarget) -> Result<String> {
        if let Some((_, name)) = self.instances.iter().find(|(t, _)| t == target) {
            return Ok(name.clone());
        }
        let t = runtime::template(&mut self.env, target).map_err(err)?;
        let index_only = matches!(target, c::CallTarget::Function(_, types, _) if types.is_empty())
            && t.definition.deed_contract.as_ref().is_some_and(|contract| {
                !t.definition.permission_step && !contract.index_inputs.is_empty()
            });
        if t.definition.intrinsic.is_some() || index_only {
            let mut f = t.substitution.signature(t.definition);
            f.name = self.layouts.fresh();
            f.lparams.clear();
            let name = f.name.clone();
            let f = self.signature(f)?;
            self.instances.push((target.clone(), name.clone()));
            let index = self.functions.len();
            self.functions.push(f);
            if index_only && let Some(body) = &t.definition.body {
                // There is no ordinary type selection to adapt. Register the
                // entry before lowering its body so recursive calls can use it.
                let body = self.statement(&t.substitution.statement(body))?;
                self.functions[index].body = Some(body);
            }
            return Ok(name);
        }
        let plan = if let Some(i) = self.plans.iter().position(|p| p.identity == t.identity) {
            i
        } else {
            let i = self.plans.len();
            self.plans.push(Plan::new(
                self.env.program,
                t.identity,
                t.definition.clone(),
                self.layouts.fresh(),
            )?);
            i
        };
        let name = self.layouts.fresh();
        self.instances.push((target.clone(), name.clone()));
        self.pending.push_back(Instance {
            plan,
            name: name.clone(),
            substitution: t.substitution,
        });
        Ok(name)
    }
    fn operand(&mut self, o: &c::Operand) -> Result<c::Operand> {
        Ok(match o {
            c::Operand::FnInstance(t) => c::Operand::FnAddr(self.instance(t)?),
            _ => o.clone(),
        })
    }
    fn args(&mut self, args: &[c::Arg]) -> Result<Vec<c::Arg>> {
        args.iter()
            .map(|a| {
                Ok(match a {
                    c::Arg::Val(o) => c::Arg::Val(self.operand(o)?),
                    _ => a.clone(),
                })
            })
            .collect()
    }
    fn rval(&mut self, r: &c::RVal) -> Result<c::RVal> {
        Ok(match r {
            c::RVal::Instance(t, args, ls, gs) => {
                c::RVal::Call(self.instance(t)?, self.args(args)?, ls.clone(), gs.clone())
            }
            c::RVal::Construct(t, fs) => {
                let c::Ty::Named(n) = self.layouts.ty(t).map_err(err)? else {
                    return Err(err("generic constructor has no concrete layout"));
                };
                c::RVal::Struct(
                    n,
                    fs.iter()
                        .map(|(n, o)| Ok((n.clone(), self.operand(o)?)))
                        .collect::<Result<_>>()?,
                )
            }
            c::RVal::Variant(t, n, os) => {
                let c::Ty::Named(t) = self.layouts.ty(t).map_err(err)? else {
                    return Err(err("generic variant has no concrete layout"));
                };
                c::RVal::Enum(
                    t,
                    n.clone(),
                    os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?,
                )
            }
            c::RVal::Use(o) => c::RVal::Use(self.operand(o)?),
            c::RVal::Unary(op, o) => c::RVal::Unary(*op, self.operand(o)?),
            c::RVal::Prim(n, a, b) => c::RVal::Prim(n.clone(), self.operand(a)?, self.operand(b)?),
            c::RVal::Call(n, args, ls, gs) => {
                c::RVal::Call(n.clone(), self.args(args)?, ls.clone(), gs.clone())
            }
            c::RVal::CallPtr(o, args) => c::RVal::CallPtr(self.operand(o)?, self.args(args)?),
            c::RVal::Struct(n, fs) => c::RVal::Struct(
                n.clone(),
                fs.iter()
                    .map(|(n, o)| Ok((n.clone(), self.operand(o)?)))
                    .collect::<Result<_>>()?,
            ),
            c::RVal::Enum(n, v, os) => c::RVal::Enum(
                n.clone(),
                v.clone(),
                os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?,
            ),
            c::RVal::EmptyArray(t) => c::RVal::EmptyArray(self.layouts.ty(t).map_err(err)?),
            c::RVal::ArrayRepeat(o, n) => c::RVal::ArrayRepeat(self.operand(o)?, *n),
            c::RVal::Array(os) => {
                c::RVal::Array(os.iter().map(|o| self.operand(o)).collect::<Result<_>>()?)
            }
            _ => r.clone(),
        })
    }
    fn statement(&mut self, s: &c::Stmt) -> Result<c::Stmt> {
        Ok(match s {
            c::Stmt::Block(ss) => c::Stmt::Block(
                ss.iter()
                    .map(|s| self.statement(s))
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::Var(n, t) if *t != c::Ty::Named("_".into()) => {
                c::Stmt::Var(n.clone(), self.layouts.ty(t).map_err(err)?)
            }
            c::Stmt::Assign(p, r) => c::Stmt::Assign(p.clone(), self.rval(r)?),
            c::Stmt::Ite(o, a, b) => c::Stmt::Ite(
                self.operand(o)?,
                Box::new(self.statement(a)?),
                Box::new(self.statement(b)?),
            ),
            c::Stmt::CaseE(o, arms) => c::Stmt::CaseE(
                self.operand(o)?,
                arms.iter()
                    .map(|a| {
                        Ok(c::Arm {
                            body: self.statement(&a.body)?,
                            ..a.clone()
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::CasePlace(mode, p, arms) => c::Stmt::CasePlace(
                *mode,
                p.clone(),
                arms.iter()
                    .map(|a| {
                        Ok(c::Arm {
                            body: self.statement(&a.body)?,
                            ..a.clone()
                        })
                    })
                    .collect::<Result<_>>()?,
            ),
            c::Stmt::Loop(n, b) => c::Stmt::Loop(n.clone(), Box::new(self.statement(b)?)),
            c::Stmt::Ret(o, gs) => c::Stmt::Ret(self.operand(o)?, gs.clone()),
            c::Stmt::Assert(o) => c::Stmt::Assert(self.operand(o)?),
            c::Stmt::Store(n, o, k) => c::Stmt::Store(n.clone(), self.operand(o)?, k.clone()),
            c::Stmt::DeedStep(step) => match step.as_ref() {
                c::DeedStep::RuntimeReturn(value, ..) => c::Stmt::Ret(self.operand(value)?, vec![]),
                c::DeedStep::RuntimeCall(destination, name, args, ..) => c::Stmt::Assign(
                    destination.clone(),
                    c::RVal::Call(name.clone(), self.args(args)?, vec![], vec![]),
                ),
                c::DeedStep::RuntimeCallInstance(destination, target, args, ..) => c::Stmt::Assign(
                    destination.clone(),
                    c::RVal::Call(self.instance(target)?, self.args(args)?, vec![], vec![]),
                ),
                _ => s.clone(),
            },
            // Core has checked the instance already. An erased step does
            // not require a dictionary entry or a runtime specialization.
            c::Stmt::StepInstance(..) => c::Stmt::Skip,
            c::Stmt::HoldCall(x, n, args, ls, gs) => c::Stmt::HoldCall(
                x.clone(),
                n.clone(),
                self.args(args)?,
                ls.clone(),
                gs.clone(),
            ),
            c::Stmt::HoldCallInstance(name, target, args, needs, gives) => c::Stmt::HoldCall(
                name.clone(),
                self.instance(target)?,
                self.args(args)?,
                needs.clone(),
                gives.clone(),
            ),
            c::Stmt::EnterInstance(value, enter, exit, place, binds) => {
                proverb_core::generics::calls::check_scope_pair(self.env.program, enter, exit)
                    .map_err(err)?;
                let begin = self.instance(enter)?;
                self.instance(exit)?;
                c::Stmt::Enter(value.clone(), begin, place.clone(), binds.clone())
            }
            _ => s.clone(),
        })
    }
    fn signature(&mut self, mut f: c::FnDecl) -> Result<c::FnDecl> {
        f.body = None;
        for p in f.params.iter_mut().chain(&mut f.needs) {
            p.ty = self.layouts.ty(&p.ty).map_err(err)?;
        }
        f.ret = self.layouts.ty(&f.ret).map_err(err)?;
        for (_, t) in &mut f.gives {
            *t = self.layouts.ty(t).map_err(err)?;
        }
        Ok(f)
    }
    fn run(mut self, threads: usize) -> Result<Program> {
        let mut projection_helpers = FxMap::default();
        // Checked deed helpers have no runtime entry. Keep the remaining
        // declarations in order and append instances outside that prefix.
        let roots = self
            .env
            .program
            .fns
            .iter()
            .filter(|f| !f.permission_step || f.deed_contract.is_none());
        self.functions.extend(roots.clone().cloned());
        for (index, f) in roots.enumerate() {
            let mut out = self.signature(f.clone())?;
            out.body = f.body.as_ref().map(|b| self.statement(b)).transpose()?;
            self.functions[index] = out;
        }
        while let Some(instance) = self.pending.pop_front() {
            let plan = &self.plans[instance.plan];
            let signature = instance.substitution.function(&c::FnDecl {
                body: None,
                ..plan.definition.clone()
            });
            let slots = plan
                .slots
                .iter()
                .map(|(_, t)| instance.substitution.ty(t))
                .collect::<Vec<_>>();
            let ops = plan.operations.clone();
            let slot_names = plan
                .slots
                .iter()
                .map(|(n, _)| n.clone())
                .collect::<Vec<_>>();
            let mut f = self.signature(signature)?;
            f.name = instance.name;
            let function = self.functions.len();
            let slots = slots
                .iter()
                .map(|t| self.layouts.ty(t).map_err(err))
                .collect::<Result<Vec<_>>>()?;
            // Preparation collects the instance's slot types, but these are
            // declarations only: this skeleton is replaced by a stack adapter.
            f.body = Some(c::Stmt::Block(
                slot_names
                    .iter()
                    .zip(&slots)
                    .skip(f.params.len())
                    .map(|(n, t)| c::Stmt::Var(n.clone(), t.clone()))
                    .collect(),
            ));
            self.functions.push(f);
            let mut helpers = vec![];
            for op in ops {
                let body = self.statement(&instance.substitution.statement(&op.body))?;
                let params: Vec<_> = op
                    .roots
                    .iter()
                    .enumerate()
                    .map(|(j, &i)| c::Param {
                        name: format!("r{j}"),
                        mode: op.modes[j],
                        ty: if op.outputs_address(j) {
                            c::Ty::Ptr(Box::new(c::Ty::Unit))
                        } else {
                            slots[i].clone()
                        },
                    })
                    .collect();
                let key = serde_json::to_string(&(&params, &body, &op.projected_outputs))
                    .map_err(|e| err(e.to_string()))?;
                if let Some(i) = self.helper_cache.get(&key) {
                    helpers.push(*i);
                    continue;
                }
                let helper = c::FnDecl {
                    trusted: None,
                    intrinsic: None,
                    permission_step: false,
                    deed_contract: None,
                    name: self.layouts.fresh(),
                    linkage: c::Linkage::Internal,
                    params,
                    lparams: vec![],
                    needs: vec![],
                    needs_p: vec![],
                    ret: c::Ty::Unit,
                    gives: vec![],
                    gives_p: vec![],
                    lresults: vec![],
                    ret_mode: c::Mode::Val,
                    typed_postcondition: None,
                    body: Some(c::Stmt::Block(vec![
                        body,
                        c::Stmt::Ret(c::Operand::Unit, vec![]),
                    ])),
                };
                if let Some(outputs) = op.projected_outputs {
                    projection_helpers.insert(self.functions.len(), outputs);
                }
                self.helper_cache.insert(key, self.functions.len());
                helpers.push(self.functions.len());
                self.functions.push(helper);
            }
            self.compiled.push(CompiledInstance {
                plan: instance.plan,
                function,
                helpers,
                slots,
            });
        }
        let mut layouts = self.layouts.finish();
        layouts.fns = self.functions;
        let checked = LoweringInput::prepare(&layouts)?;
        // Skeletons have no return and no effects. They are replaced below;
        // neither core checking nor backend verification consumes them.
        let mut out = erase_monomorphic(&checked, threads, &projection_helpers)?;
        let mut runtime = Runtime {
            program: &mut out,
            shims: FxMap::default(),
        };
        let mut shared = vec![];
        for plan in &self.plans {
            shared.push(runtime.shared(plan)?);
        }
        for i in &self.compiled {
            let types = i
                .slots
                .iter()
                .map(|t| checked.ty(t)?.ok_or_else(|| err("logical dictionary slot")))
                .collect::<Result<Vec<_>>>()?;
            runtime.adapter(&self.plans[i.plan], i, &types, &shared[i.plan])?;
        }
        Ok(out)
    }
}

struct Shared {
    function: usize,
    frame: usize,
    dictionary: usize,
}
struct Runtime<'a> {
    program: &'a mut Program,
    shims: FxMap<usize, usize>,
}
impl Runtime<'_> {
    fn intern(&mut self, ty: Type) -> TypeId {
        if let Some(i) = self.program.types.iter().position(|t| *t == ty) {
            return TypeId(i);
        }
        let i = TypeId(self.program.types.len());
        self.program.types.push(ty);
        i
    }
    fn function(&self, name: String, result: TypeId) -> Function {
        Function {
            name,
            linkage: Linkage::Internal,
            params: vec![],
            result,
            locals: vec![],
            body: None,
            statements: vec![],
        }
    }
    fn local(f: &mut Function, name: impl Into<String>, ty: TypeId) -> LocalId {
        let i = LocalId(f.locals.len());
        f.locals.push(Local {
            name: name.into(),
            ty,
        });
        i
    }
    fn parameter(f: &mut Function, name: impl Into<String>, ty: TypeId, mode: Mode) -> LocalId {
        let i = Self::local(f, name, ty);
        f.params.push(Param { local: i, mode });
        i
    }
    fn stmt(f: &mut Function, s: Stmt) -> StmtId {
        let i = StmtId(f.statements.len());
        f.statements.push(s);
        i
    }
    fn assign(f: &mut Function, local: LocalId, value: Value) -> StmtId {
        Self::stmt(f, Stmt::Assign(Place::local(local), value))
    }
    fn raw(&mut self) -> TypeId {
        let unit = self.intern(Type::Unit);
        self.intern(Type::Pointer(unit))
    }
    fn record(&mut self, name: String, fields: Vec<TypeId>) -> (usize, TypeId) {
        let i = self.program.structs.len();
        self.program.structs.push(Struct {
            name,
            linkage: Linkage::Internal,
            copy: true,
            discard: true,
            has_erased_fields: false,
            fields: fields
                .into_iter()
                .enumerate()
                .map(|(i, ty)| Field {
                    name: format!("f{i}"),
                    ty,
                })
                .collect(),
        });
        (i, self.intern(Type::Struct(i)))
    }
    fn shared(&mut self, plan: &Plan) -> Result<Shared> {
        let raw = self.raw();
        let unit = self.intern(Type::Unit);
        let (frame, frame_ty) = self.record(
            format!("{:?} frame", plan.identity),
            vec![raw; plan.slots.len() + plan.projection_slots.len()],
        );
        let mut callbacks = vec![];
        for op in &plan.operations {
            callbacks
                .push(self.intern(Type::FnPtr(vec![(Mode::Value, raw); op.roots.len()], unit)));
        }
        let (dictionary, dict_ty) =
            self.record(format!("{:?} dictionary", plan.identity), callbacks);
        let mut f = self.function(format!("{:?} shared body", plan.identity), unit);
        Self::parameter(
            &mut f,
            "frame",
            frame_ty,
            if plan.projection_slots.is_empty() && plan.definition.ret_mode == c::Mode::Val {
                Mode::Shared
            } else {
                Mode::Mutable
            },
        );
        Self::parameter(&mut f, "dictionary", dict_ty, Mode::Shared);
        let body = self.control(plan, &mut f, &plan.control, &mut BTreeMap::new(), &mut 0)?;
        f.body = Some(body);
        let function = self.program.functions.len();
        self.program.functions.push(f);
        Ok(Shared {
            function,
            frame,
            dictionary,
        })
    }
    fn boolean(
        &mut self,
        plan: &Plan,
        f: &mut Function,
        o: &c::Operand,
    ) -> Result<(Vec<StmtId>, Operand)> {
        if let c::Operand::Bool(b) = o {
            return Ok((vec![], Operand::Bool(*b)));
        }
        let (c::Operand::Copy(c::Place::Loc(n)) | c::Operand::Move(c::Place::Loc(n))) = o else {
            return Err(err("dictionary condition needs a bool local"));
        };
        let i = plan
            .slots
            .iter()
            .position(|(s, _)| s == n)
            .ok_or_else(|| err("unknown dictionary condition"))?;
        if plan.slots[i].1 != c::Ty::Bool {
            return Err(err("dictionary condition is not statically bool"));
        }
        let boolean = self.intern(Type::Bool);
        let ptr_ty = self.intern(Type::Pointer(boolean));
        let ptr = Self::local(f, "condition address", ptr_ty);
        let value = Self::local(f, "condition", boolean);
        let ss = vec![
            Self::assign(
                f,
                ptr,
                Value::PointerCast(Operand::Read(Place::local(LocalId(0)).field(i)), ptr_ty),
            ),
            Self::assign(f, value, Value::Load(ptr)),
        ];
        Ok((ss, Operand::Read(Place::local(value))))
    }
    fn scalar_type(&mut self, ty: &c::Ty) -> Result<TypeId> {
        Ok(self.intern(match ty {
            c::Ty::Int(32) | c::Ty::TargetInt(32, false) => Type::U32,
            c::Ty::TargetInt(bits, signed) => Type::Integer {
                bits: *bits,
                signed: *signed,
            },
            c::Ty::Int(bits) => Type::Integer {
                bits: *bits,
                signed: false,
            },
            c::Ty::SInt(bits) => Type::Integer {
                bits: *bits,
                signed: true,
            },
            c::Ty::Bool => Type::Bool,
            c::Ty::Char => Type::Char,
            c::Ty::Float(w) => Type::Float(*w),
            c::Ty::Unit => Type::Unit,
            _ => return Err(err("a shared scalar operation depends on a generic layout")),
        }))
    }
    fn slot_pointer(
        &mut self,
        plan: &Plan,
        f: &mut Function,
        n: &str,
        ss: &mut Vec<StmtId>,
    ) -> Result<(LocalId, TypeId)> {
        let i = plan
            .slots
            .iter()
            .position(|(s, _)| s == n)
            .ok_or_else(|| err("unknown primitive slot"))?;
        let ty = self.scalar_type(&plan.slots[i].1)?;
        let ptr = self.intern(Type::Pointer(ty));
        let address = Self::local(f, "scalar address", ptr);
        ss.push(Self::assign(
            f,
            address,
            Value::PointerCast(Operand::Read(Place::local(LocalId(0)).field(i)), ptr),
        ));
        Ok((address, ty))
    }
    fn scalar_operand(
        &mut self,
        plan: &Plan,
        f: &mut Function,
        o: &c::Operand,
        ss: &mut Vec<StmtId>,
    ) -> Result<Operand> {
        Ok(match o {
            c::Operand::Copy(c::Place::Loc(n)) | c::Operand::Move(c::Place::Loc(n)) => {
                let (address, ty) = self.slot_pointer(plan, f, n, ss)?;
                let value = Self::local(f, "scalar value", ty);
                ss.push(Self::assign(f, value, Value::Load(address)));
                Operand::Read(Place::local(value))
            }
            c::Operand::Nat(n) => Operand::U32(
                (*n).try_into()
                    .map_err(|_| err("u32 literal outside its range"))?,
            ),
            c::Operand::TargetInteger(32, false, n) => {
                Operand::U32(n.parse().map_err(|_| err("invalid u32 literal"))?)
            }
            c::Operand::Integer(bits, signed, n) | c::Operand::TargetInteger(bits, signed, n) => {
                Operand::Integer {
                    bits: *bits,
                    signed: *signed,
                    value: IntegerValue::parse(n, *signed)
                        .ok_or_else(|| err("invalid integer literal"))?,
                }
            }
            c::Operand::Bool(b) => Operand::Bool(*b),
            c::Operand::Unit => Operand::Unit,
            _ => return Err(err("unsupported shared scalar operand")),
        })
    }
    fn primitive(&mut self, plan: &Plan, f: &mut Function, s: &c::Stmt) -> Result<StmtId> {
        let c::Stmt::Assign(c::Place::Loc(n), r) = s else {
            return Err(err("invalid shared primitive recipe"));
        };
        let mut ss = vec![];
        let value = match r {
            c::RVal::Use(o) => Value::Use(self.scalar_operand(plan, f, o, &mut ss)?),
            c::RVal::Prim(op, a, b) => {
                let op = match proverb_core::intern::integer_op(op)
                    .map_or(op.as_str(), |(base, _, _)| base)
                {
                    "add" => Op::Add,
                    "sub" => Op::Sub,
                    "mul" => Op::Mul,
                    "div" => Op::Div,
                    "mod" => Op::Mod,
                    "shl32" | "shl" => Op::Shl,
                    "shr32" | "shr" => Op::Shr,
                    "band" => Op::BitAnd,
                    "bor" => Op::BitOr,
                    "bxor" => Op::BitXor,
                    "eq" => Op::Eq,
                    "lt" => Op::Lt,
                    "ne" => Op::Ne,
                    _ => return Err(err(format!("unsupported shared primitive {op}"))),
                };
                Value::Prim(
                    op,
                    super::lower::legacy_overflow(op),
                    self.scalar_operand(plan, f, a, &mut ss)?,
                    self.scalar_operand(plan, f, b, &mut ss)?,
                )
            }
            _ => return Err(err("invalid shared primitive operation")),
        };
        let (address, ty) = self.slot_pointer(plan, f, n, &mut ss)?;
        let result = Self::local(f, "scalar result", ty);
        ss.push(Self::assign(f, result, value));
        ss.push(Self::stmt(
            f,
            Stmt::Store(address, Operand::Read(Place::local(result))),
        ));
        Ok(Self::stmt(f, Stmt::Block(ss)))
    }
    fn control(
        &mut self,
        plan: &Plan,
        f: &mut Function,
        s: &Control,
        loops: &mut BTreeMap<String, usize>,
        next_loop: &mut usize,
    ) -> Result<StmtId> {
        let out = match s {
            Control::Block(ss) => Stmt::Block(
                ss.iter()
                    .map(|s| self.control(plan, f, s, loops, next_loop))
                    .collect::<Result<_>>()?,
            ),
            Control::AliasSlot {
                destination,
                source,
            } => Stmt::Assign(
                Place::local(LocalId(0)).field(*destination),
                Value::Use(Operand::Read(Place::local(LocalId(0)).field(*source))),
            ),
            Control::RestoreSlot(home) => Stmt::Assign(
                Place::local(LocalId(0)).field(plan.projection_slots[*home]),
                Value::Use(Operand::Read(
                    Place::local(LocalId(0)).field(plan.slots.len() + *home),
                )),
            ),
            Control::Operation(i) => {
                let unit = self.intern(Type::Unit);
                let local = Self::local(f, "operation", unit);
                let op = &plan.operations[*i];
                let mut args = Vec::with_capacity(op.roots.len());
                let mut code = Vec::new();
                for (position, &root) in op.roots.iter().enumerate() {
                    let field = Place::local(LocalId(0)).field(root);
                    let value = if op.outputs_address(position) {
                        let raw = self.raw();
                        let pointer = self.intern(Type::Pointer(raw));
                        let addr = Self::local(f, "projection destination", pointer);
                        code.push(Self::assign(f, addr, Value::Address(field)));
                        let erased = Self::local(f, "erased projection destination", raw);
                        code.push(Self::assign(
                            f,
                            erased,
                            Value::PointerCast(Operand::Read(Place::local(addr)), raw),
                        ));
                        Operand::Read(Place::local(erased))
                    } else {
                        Operand::Read(field)
                    };
                    args.push(Arg::Value(value));
                }
                let call = Stmt::Assign(
                    Place::local(local),
                    Value::CallPtr(Operand::Read(Place::local(LocalId(1)).field(*i)), args),
                );
                if code.is_empty() {
                    call
                } else {
                    code.push(Self::stmt(f, call));
                    Stmt::Block(code)
                }
            }
            Control::Primitive(s) => return self.primitive(plan, f, s),
            Control::If(o, a, b) => {
                let (mut ss, o) = self.boolean(plan, f, o)?;
                let a = self.control(plan, f, a, loops, next_loop)?;
                let b = self.control(plan, f, b, loops, next_loop)?;
                ss.push(Self::stmt(f, Stmt::If(o, a, b)));
                Stmt::Block(ss)
            }
            Control::Select(tag, arms) => {
                let mut ss = vec![];
                let tag = self.scalar_operand(
                    plan,
                    f,
                    &c::Operand::Copy(c::Place::Loc(tag.clone())),
                    &mut ss,
                )?;
                let boolean = self.intern(Type::Bool);
                let mut next = Self::stmt(f, Stmt::Abort);
                for (i, arm) in arms.iter().enumerate().rev() {
                    let cond = Self::local(f, "variant selected", boolean);
                    let compare = Self::assign(
                        f,
                        cond,
                        Value::Prim(
                            Op::Eq,
                            Overflow::Checked,
                            tag.clone(),
                            Operand::U32(i.try_into().map_err(|_| err("too many enum branches"))?),
                        ),
                    );
                    let body = self.control(plan, f, arm, loops, next_loop)?;
                    let branch =
                        Self::stmt(f, Stmt::If(Operand::Read(Place::local(cond)), body, next));
                    next = Self::stmt(f, Stmt::Block(vec![compare, branch]));
                }
                ss.push(next);
                Stmt::Block(ss)
            }
            Control::Loop(n, b) => {
                let i = *next_loop;
                *next_loop += 1;
                let outer = loops.insert(n.clone(), i);
                let b = self.control(plan, f, b, loops, next_loop)?;
                if let Some(outer) = outer {
                    loops.insert(n.clone(), outer);
                } else {
                    loops.remove(n);
                }
                Stmt::Loop(i, b)
            }
            Control::Break(n) => {
                Stmt::Break(*loops.get(n).ok_or_else(|| err("unknown dictionary loop"))?)
            }
            Control::Continue(n) => {
                Stmt::Continue(*loops.get(n).ok_or_else(|| err("unknown dictionary loop"))?)
            }
            Control::Return => Stmt::Return(Operand::Unit),
            Control::Unreachable => Stmt::Unreachable,
            Control::Abort => Stmt::Abort,
            Control::Assert(o) => {
                let (mut ss, o) = self.boolean(plan, f, o)?;
                ss.push(Self::stmt(f, Stmt::Assert(o)));
                Stmt::Block(ss)
            }
        };
        Ok(Self::stmt(f, out))
    }
    fn shim(&mut self, helper: usize) -> usize {
        if let Some(i) = self.shims.get(&helper) {
            return *i;
        }
        let raw = self.raw();
        let unit = self.intern(Type::Unit);
        let helper_f = self.program.functions[helper].clone();
        let mut f = self.function(format!("{} dictionary entry", helper_f.name), unit);
        let mut ss = vec![];
        let mut args = vec![];
        for (i, p) in helper_f.params.iter().enumerate() {
            let input = Self::parameter(&mut f, format!("raw{i}"), raw, Mode::Value);
            let ty = self.intern(Type::Pointer(helper_f.locals[p.local.0].ty));
            let ptr = Self::local(&mut f, format!("typed{i}"), ty);
            ss.push(Self::assign(
                &mut f,
                ptr,
                Value::PointerCast(Operand::Read(Place::local(input)), ty),
            ));
            args.push(match p.mode {
                Mode::Shared => Arg::Shared(Place::local(ptr).deref()),
                Mode::Mutable => Arg::Mutable(Place::local(ptr).deref()),
                Mode::Value => unreachable!("operation roots are borrowed"),
            });
        }
        let result = Self::local(&mut f, "result", unit);
        ss.push(Self::assign(&mut f, result, Value::Call(helper, args)));
        ss.push(Self::stmt(&mut f, Stmt::Return(Operand::Unit)));
        f.body = Some(Self::stmt(&mut f, Stmt::Block(ss)));
        let i = self.program.functions.len();
        self.program.functions.push(f);
        self.shims.insert(helper, i);
        i
    }
    fn adapter(
        &mut self,
        plan: &Plan,
        instance: &CompiledInstance,
        slots: &[TypeId],
        shared: &Shared,
    ) -> Result<()> {
        let unit = self.intern(Type::Unit);
        let raw = self.raw();
        let original = &self.program.functions[instance.function];
        let mut f = self.function(original.name.clone(), original.result);
        for (i, p) in plan.definition.params.iter().enumerate() {
            Self::parameter(
                &mut f,
                p.name.clone(),
                slots[i],
                match p.mode {
                    c::Mode::Val => Mode::Value,
                    c::Mode::Shr => Mode::Shared,
                    c::Mode::Mut => Mode::Mutable,
                },
            );
        }
        for (i, ty) in slots.iter().enumerate().skip(f.params.len()) {
            Self::local(&mut f, plan.slots[i].0.clone(), *ty);
        }
        let mut ss = vec![];
        let mut pointers = vec![];
        for (i, ty) in slots.iter().enumerate() {
            let pointer = self.intern(Type::Pointer(*ty));
            let address = Self::local(&mut f, "slot address", pointer);
            ss.push(Self::assign(
                &mut f,
                address,
                Value::Address(Place::local(LocalId(i))),
            ));
            let erased = Self::local(&mut f, "erased slot address", raw);
            ss.push(Self::assign(
                &mut f,
                erased,
                Value::PointerCast(Operand::Read(Place::local(address)), raw),
            ));
            pointers.push(Operand::Read(Place::local(erased)));
        }
        for &slot in &plan.projection_slots {
            pointers.push(pointers[slot].clone());
        }
        let frame_ty = self.intern(Type::Struct(shared.frame));
        let frame = Self::local(&mut f, "frame", frame_ty);
        ss.push(Self::assign(
            &mut f,
            frame,
            Value::Struct(shared.frame, pointers),
        ));
        let dict_ty = self.intern(Type::Struct(shared.dictionary));
        let dictionary = Self::local(&mut f, "dictionary", dict_ty);
        let callbacks = instance
            .helpers
            .iter()
            .map(|&i| Operand::Function(self.shim(i)))
            .collect();
        ss.push(Self::assign(
            &mut f,
            dictionary,
            Value::Struct(shared.dictionary, callbacks),
        ));
        let done = Self::local(&mut f, "done", unit);
        ss.push(Self::assign(
            &mut f,
            done,
            Value::Call(
                shared.function,
                vec![
                    if plan.projection_slots.is_empty() && plan.definition.ret_mode == c::Mode::Val
                    {
                        Arg::Shared(Place::local(frame))
                    } else {
                        Arg::Mutable(Place::local(frame))
                    },
                    Arg::Shared(Place::local(dictionary)),
                ],
            ),
        ));
        let returned = if plan.definition.ret_mode != c::Mode::Val {
            let result_type = f.result;
            let typed = Self::local(&mut f, "returned place", result_type);
            ss.push(Self::assign(
                &mut f,
                typed,
                Value::PointerCast(
                    Operand::Read(Place::local(frame).field(plan.result)),
                    result_type,
                ),
            ));
            typed
        } else {
            LocalId(plan.result)
        };
        ss.push(Self::stmt(
            &mut f,
            Stmt::Return(Operand::Read(Place::local(returned))),
        ));
        f.body = Some(Self::stmt(&mut f, Stmt::Block(ss)));
        self.program.functions[instance.function] = f;
        Ok(())
    }
}

pub(super) fn compile(checked: &Checked<'_>, threads: usize) -> Result<Program> {
    let source = checked.source();
    Builder {
        env: Environment::new(source),
        layouts: LayoutBuilder::new(source).map_err(err)?,
        functions: vec![],
        plans: vec![],
        instances: vec![],
        pending: VecDeque::new(),
        compiled: vec![],
        helper_cache: FxMap::default(),
    }
    .run(threads)
}
