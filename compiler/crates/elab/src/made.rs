//! Finish made statics after all the client bodies are present. The
//! evaluator sees only a closed projection of a checked initializer.
//! The normal program check still validates every completed data tree.
use crate::from_source::Stop;
use crate::from_typed::{FactSearch, FnOrigins, SourceError, SourceMessage};
use proverb_core::chapter13::{self as c, Const, Datum, Ty, kernel::Kernel};
use proverb_erase::chapter13::{Checked13, Erasure, Specialization};
use proverb_eval::{Budget, NoHost, Prepared, Val};
use proverb_store::terms::Store;
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct Cache {
    instances: proverb_core::generics::instances::Instances,
    inputs: c::check::RunInputs,
    // The projection includes the target, all called bodies and plain
    // static data. No local term or type id survives between revisions.
    results: BTreeMap<String, (proverb_erase::Program, Val)>,
    pub(crate) evaluations: usize,
}

fn failure<'a>(
    mut origins: impl Iterator<Item = &'a FnOrigins>,
    name: &str,
    message: SourceMessage,
) -> Stop {
    let why = message.render();
    let help = match message {
        SourceMessage::UnstorableStatic => {
            "Use a handle to a whole plain static. For a generic function, store the address of a non-generic wrapper."
        }
        _ => "Use a constant initializer that returns a value within the evaluation limits.",
    };
    let at = origins.find(|o| o.name == name).map(|o| (o.file, o.decl));
    Stop {
        input_error: None,
        stage: "constant evaluation",
        diagnostic: at.map(|(file, node)| {
            let error = SourceError {
                file,
                code: 330,
                message,
                help: help.into(),
            };
            (Box::new(error), node)
        }),
        why,
        internal: false,
        at,
    }
}

fn reason(stop: proverb_eval::Stop) -> String {
    use proverb_eval::{Bound, Stop::*};
    match stop {
        Abort => "the static initializer aborts".into(),
        Over(b) => format!(
            "the static initializer exceeds the {} limit",
            match b {
                Bound::Steps => "evaluation step",
                Bound::Bytes => "evaluation memory",
                Bound::Depth => "evaluation depth",
            }
        ),
        Stuck(_) => {
            "the static initializer uses an operation unavailable during compilation".into()
        }
    }
}

fn trace(message: &mut String, ir: &proverb_erase::Program, calls: &[usize]) {
    use std::fmt::Write;
    let groups: Vec<_> = calls.chunk_by(|a, b| a == b).collect();
    for (i, group) in groups.iter().enumerate() {
        if groups.len() > 8 && (4..groups.len() - 4).contains(&i) {
            if i == 4 {
                let omitted: usize = groups[4..groups.len() - 4].iter().map(|g| g.len()).sum();
                write!(message, " … ({omitted} calls omitted) …").unwrap();
            }
            continue;
        }
        let path = &ir.functions[group[0]].name;
        let called = path.rsplit("::").next().unwrap_or(path);
        write!(message, " while calling `{called}`").unwrap();
        if group.len() > 1 {
            write!(message, " ({} calls)", group.len()).unwrap();
        }
    }
}

pub(crate) fn finish<'a, I: Iterator<Item = &'a FnOrigins>>(
    st: &mut Store,
    p: &mut c::Program,
    origins: impl Fn() -> I,
    lib: Option<&c::kernel::LibraryKernel>,
    threads: usize,
    cache: Option<&mut Cache>,
) -> Result<(), Stop> {
    let mut cold = Cache::default();
    let cache = cache.unwrap_or(&mut cold);
    cache.evaluations = 0;
    let mut pending = vec![];
    for (i, d) in p.statics.iter().enumerate() {
        if let Datum::Run { f, .. } = &d.init {
            pending.push((i, f.clone()));
        }
    }
    if pending.is_empty() {
        *cache = Cache::default();
        return Ok(());
    }
    let rejected = |error: c::error::CoreError| Stop {
        stage: "checking initializer inputs",
        why: error.to_string(),
        internal: false,
        diagnostic: None,
        at: None,
        input_error: Some(Box::new((error, origins().cloned().collect()))),
    };
    // Specialization here precedes the driver's normal growth check.
    // Refuse endless instantiation before asking for a closed projection.
    use proverb_core::generics::instances::Library;
    let follow = if lib.is_some() {
        Library::Checked
    } else {
        Library::Follow
    };
    if let Some(error) = cache.instances.check(p, follow).rejected {
        return Err(rejected(error.error()));
    }
    let mut checked = p.clone();
    let positions = cache
        .inputs
        .check(st, &mut checked, &FactSearch, lib, threads)
        .map_err(rejected)?;
    let mut values = Vec::new();
    {
        let input = Checked13::again(st, &checked, positions.clone());
        let plan = Erasure::new(&input, input.target(), Specialization::AlwaysSpecialize)
            .map_err(|e| {
                failure(
                    origins(),
                    &pending[0].1,
                    SourceMessage::Text(e.message.into()),
                )
            })?
            .for_initializers(&cache.inputs);
        let mut old = std::mem::take(&mut cache.results);
        for (i, name) in pending {
            let fail = |why: String| failure(origins(), &name, SourceMessage::Text(why.into()));
            let ir = plan
                .root(&name)
                .ok_or_else(|| fail("the static initializer has no executable body".into()))?
                .collect(threads)
                .map_err(|e| fail(e.message))?;
            let result = match old.remove(&name) {
                Some((previous, v)) if ir == previous => v,
                _ => {
                    proverb_codegen::verify(&ir, threads).map_err(fail)?;
                    let run = Prepared::new(&ir, 0, |_| false).map_err(|e| fail(reason(e)))?;
                    cache.evaluations += 1;
                    let mut calls = Vec::new();
                    run.evaluate_traced(vec![], Budget::default(), &mut NoHost, &mut calls)
                        .0
                        .map_err(|e| {
                            let mut message = reason(e);
                            // The entry is synthetic. Show only the calls in source.
                            trace(&mut message, &ir, calls.get(1..).unwrap_or_default());
                            fail(message)
                        })?
                }
            };
            cache.results.insert(name.clone(), (ir, result));
            values.push((i, name));
        }
    }
    let k = Kernel::of_types(&checked);
    for (i, name) in values {
        let (ir, val) = &cache.results[&name];
        let fail = || failure(origins(), &name, SourceMessage::UnstorableStatic);
        let d = &checked.statics[i];
        let ty = if d.mutable {
            k.static_mut_of(st, &d.ty).ok_or_else(fail)?
        } else {
            d.ty.clone()
        };
        let data = datum(&k, st, &positions, ir, &ty, val).ok_or_else(fail)?;
        p.statics[i].init = Datum::Run {
            f: name,
            x: Box::new(data),
        };
    }
    Ok(())
}

fn datum(
    k: &Kernel<'_>,
    st: &mut Store,
    positions: &c::check::FunctionPositions,
    ir: &proverb_erase::Program,
    t: &Ty,
    v: &Val,
) -> Option<Datum> {
    let t = k.norm_ty(st, t);
    if k.no_bytes(st, &t) {
        return Some(Datum::Absent);
    }
    let parts = |st: &mut Store, ts: Vec<Ty>, vs: &[Val]| -> Option<Vec<Datum>> {
        let mut vs = vs.iter();
        let mut xs = vec![];
        for u in ts {
            let u = k.norm_ty(st, &u);
            let erased = match &u {
                Ty::Logical { .. } => true,
                Ty::Named { name, .. } => {
                    use c::lookup::declared;
                    declared(&k.program().structs, name).is_some_and(|d| d.phantom)
                        || declared(&k.program().enums, name).is_some_and(|d| d.phantom)
                }
                _ => false,
            };
            xs.push(if erased {
                Datum::Absent
            } else {
                datum(k, st, positions, ir, &u, vs.next()?)?
            });
        }
        vs.next().is_none().then_some(xs)
    };
    let scalar = |c| Some(Datum::Const { c });
    match (v, &t) {
        (
            Val::Int(n),
            Ty::Int {
                width,
                signed,
                size,
            },
        ) => {
            let negative = *signed && (*n as i128) < 0;
            let value = c::Integer::new(negative, if negative { n.wrapping_neg() } else { *n })?;
            scalar(Const::Int {
                value,
                width: *width,
                signed: *signed,
                size: *size,
            })
        }
        (Val::Int(bits), Ty::Float { width }) => scalar(Const::Int {
            value: c::Integer::new(false, *bits)?,
            width: *width,
            signed: false,
            size: false,
        }),
        (Val::Bool(b), Ty::Bool) => scalar(Const::Bool { value: *b }),
        (Val::Char(x), Ty::Char) => scalar(Const::Char { scalar: *x }),
        (Val::Array(vs), Ty::Array { elem, .. }) => Some(Datum::Array {
            xs: vs
                .iter()
                .map(|v| datum(k, st, positions, ir, elem, v))
                .collect::<Option<_>>()?,
        }),
        (Val::Struct(vs), _) => {
            let ts = match k.cell_of(&t) {
                Some(u) => vec![u],
                None => k.fields_of(st, &t)?.into_iter().map(|(_, u)| u).collect(),
            };
            Some(Datum::Fields {
                xs: parts(st, ts, vs)?,
            })
        }
        (Val::Enum(i, vs), _) => {
            let (v, ts) = k
                .variants(st, &t)
                .or_else(|| k.union(st, &t))?
                .into_iter()
                .nth(*i as usize)?;
            Some(Datum::Variant {
                v,
                xs: parts(st, ts, vs)?,
            })
        }
        (Val::Fn(i), Ty::FnPtr { .. }) => {
            // A specialized IR name need not name a source declaration.
            // Only rebuild addresses whose arguments are known to be empty.
            let g = ir.functions.get(*i)?.name.clone();
            let (index, _) = positions.positions(&g)?;
            let (_, sig) = k.program().fns.get(index)?;
            if !sig.type_params.is_empty() || !sig.generic.is_empty() {
                return None;
            }
            Some(Datum::Pointer {
                o: Box::new(c::Operand::FnAddr {
                    g,
                    types: Default::default(),
                    indices: Default::default(),
                    evidence: Default::default(),
                }),
            })
        }
        (Val::Ref(r), Ty::Static { .. }) if r.path.is_empty() => Some(Datum::Address {
            x: ir.statics.get(r.cell)?.name.clone(),
        }),
        (Val::Slice(r, 0, n), Ty::Static { .. }) if r.path.is_empty() => {
            let d = ir.statics.get(r.cell)?;
            match ir.types[d.ty.0] {
                proverb_erase::Type::Array(_, len) if len == *n => {
                    Some(Datum::Address { x: d.name.clone() })
                }
                _ => None,
            }
        }
        (Val::Empty, _) if k.slot_of(st, &t).is_some() => Some(Datum::Unwritten),
        _ => None,
    }
}
