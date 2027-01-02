//! Logic fns that call each other (`logic.fn.total.group`): which do, and
//! what one of them may not do.
//!
//! A cycle is lowered as one recursion ([`super::fuel`]), so a member is known
//! to the others only by its calls. Its signature is what the recursion has
//! as its type, and can name none of them.

use proverb_work::graph::components;

use super::{BTreeMap, BTreeSet, Env, SourceError, SourceMessage, Unsupported, c, t};

/// The path's last name, in quotes.
fn short(path: &str) -> String {
    format!("`{}`", path.rsplit("::").next().unwrap_or(path))
}

/// Of `fns`, by path, those that name each other: each with all of its cycle,
/// itself among them, in the order of their paths.
pub(super) fn of(fns: &BTreeMap<&str, &t::TypedDecl>) -> BTreeMap<String, Vec<String>> {
    let paths: Vec<&str> = fns.keys().copied().collect();
    let uses: Vec<Vec<usize>> = (fns.values())
        .map(|d| {
            let named = d.paths.iter();
            named
                .filter_map(|p| paths.binary_search(&p.as_str()).ok())
                .collect()
        })
        .collect();
    let mut out = BTreeMap::new();
    components(&uses, |group| {
        if group.len() > 1 {
            let mut names: Vec<String> = group.iter().map(|&i| paths[i].to_string()).collect();
            names.sort_unstable();
            for name in &names {
                out.insert(name.clone(), names.clone());
            }
        }
    });
    out
}

/// A member of the cycle `cycle` that the signature or the measure of its
/// member `path` depends on, through the logic fns between them.
pub(super) fn in_signature(env: &Env, path: &str, cycle: &[String]) -> Option<String> {
    let signature = env.logic_types.get(path)?;
    let measured = signature.measured.as_deref();
    let parts = measured.into_iter().flat_map(|s| s.parts());
    let mut left: Vec<String> = parts
        .flat_map(c::TmTree::constants)
        .map(str::to_owned)
        .collect();
    let mut seen: BTreeSet<String> = left.iter().cloned().collect();
    while let Some(name) = left.pop() {
        if cycle.contains(&name) {
            return Some(name);
        }
        let Some(def) = env.logic_fns.get(&name) else {
            continue;
        };
        for x in def.ty.constants().into_iter().chain(def.value.constants()) {
            if seen.insert(x.to_owned()) {
                left.push(x.to_owned());
            }
        }
    }
    None
}

fn refused(file: u32, node: t::NodeId, message: String, help: String) -> Unsupported {
    Unsupported {
        node,
        construct: "logic fns that call each other".into(),
        internal: false,
        origin: Some(super::ErrorOrigin::at(file)),
        diagnostic: Some(SourceError {
            file,
            code: crate::codes::LOGICAL_CYCLE.0,
            message: SourceMessage::Text(message.into()),
            help,
        }),
    }
}

/// `f`, declared at `node`, depends on the member `other` of its cycle in what
/// it states.
pub(super) fn signature_names(
    env: &Env,
    (file, node): (u32, t::NodeId),
    f: &str,
    other: &str,
    cycle: usize,
) -> Unsupported {
    let proof = env.logic_fns.get(f).map(|d| d.level == 0);
    let shape = env.logic_types.get(f).and_then(|s| s.measured.as_deref());
    let proof = proof.or(shape.map(|s| s.level == 0)).unwrap_or(false);
    let what = if proof { "statement" } else { "signature" };
    let (of, other) = (short(f), short(other));
    let why = match other == of {
        true => format!("{of} calls itself"),
        // the other one's way back to `f` is a call, or goes by one
        false if cycle == 2 => format!("{other} calls {of}"),
        false => format!("{other} and {of} call each other"),
    };
    refused(
        file,
        node,
        format!("{why}, so the {what} of {of} cannot depend on {other}"),
        format!(
            "The recursion that defines them needs what {of} takes and gives before it defines {other}. State the fact in a logic fn of its own that {other} does not call."
        ),
    )
}

/// The fn `f`, in the cycle `cycle`, names its member `other` at `node` and
/// does not call it.
pub(super) fn not_called(
    env: &Env,
    (file, node): (u32, t::NodeId),
    f: &str,
    other: &str,
    cycle: &[String],
) -> Unsupported {
    let with = match f == other {
        true => cycle.iter().find(|x| *x != f).map_or(other, |x| x),
        false => other,
    };
    let shape = env
        .logic_types
        .get(other)
        .and_then(|s| s.measured.as_deref());
    let takes = shape.map_or(0, |s| s.domains.len() - s.generic);
    let args = if takes == 1 {
        "its argument"
    } else {
        "all its arguments"
    };
    let other = short(other);
    refused(
        file,
        node,
        format!(
            "{} and {} call each other, so {other} must be called here with {args}",
            short(f),
            short(with),
        ),
        format!(
            "{other} is defined together with {}, by a recursion that knows it only at arguments with a smaller measure.",
            short(f)
        ),
    )
}

/// A call at `node` in `f` of `other`, in one cycle with it, at other type
/// arguments than `f`'s parameters, `own`.
pub(super) fn other_types(
    (file, node): (u32, t::NodeId),
    f: &str,
    other: &str,
    own: &[&str],
) -> Unsupported {
    let params: Vec<String> = own.iter().map(|x| format!("`{x}`")).collect();
    let (f, other) = (short(f), short(other));
    let message = match params.as_slice() {
        [] => format!(
            "{f} and {other} call each other, so {other} cannot take type parameters that {f} does not have"
        ),
        params => format!(
            "{other} must be called with {f}'s own {}",
            params.join(", ")
        ),
    };
    refused(
        file,
        node,
        message,
        "Logic fns that call each other are defined by one recursion, at the same types.".into(),
    )
}

/// The fns `names` depend on each other and `without`, one of them, declared
/// at `node`, has no measure.
pub(super) fn no_measure(
    (file, node): (u32, t::NodeId),
    names: &[&str],
    without: &str,
) -> Unsupported {
    let names: Vec<String> = names.iter().map(|x| short(x)).collect();
    let (last, first) = names.split_last().expect("a cycle");
    let without = short(without);
    refused(
        file,
        node,
        format!(
            "{} and {last} call each other, and {without} has no `#[decreases(..)]`",
            first.join(", ")
        ),
        format!(
            "Give each of them a measure that is smaller at every call, such as `#[decreases(n)]` on {without}."
        ),
    )
}

/// Why the logic fns at `path` among `defs`, each used by the one before it
/// and the first by the last, are not defined by one recursion: one of them
/// has no measure. None where they do not call each other, or a trait's
/// implementation has one of them.
pub(super) fn lacks_measure(
    env: &Env,
    p: &c::Program,
    st: &proverb_store::terms::Store,
    path: &[usize],
    defs: &[super::Dependent<'_>],
) -> Option<Unsupported> {
    if path.len() < 2 {
        return None;
    }
    let names: Vec<&str> = path.iter().map(|&i| defs[i].0).collect();
    let called = names.iter().skip(1).chain(names.first());
    for (f, g) in names.iter().zip(called) {
        let def = env.logic_fns.get(f)?;
        let of_trait = |witness| c::tree::tree(st, witness).constants().contains(f);
        if def.ty.constants().contains(g) || p.impls.iter().map(|i| i.witness).any(of_trait) {
            return None;
        }
    }
    let without = |i: &&usize| env.logic_fns[defs[**i].0].fuel.is_none();
    let i = *path.iter().find(without)?;
    Some(no_measure(defs[i].1?, &names, defs[i].0))
}
