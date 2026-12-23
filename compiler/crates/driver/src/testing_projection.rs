//! Differential check for collecting only selected report bridges.
//! Use fresh verification state on both sides. Comparing every packed
//! body must not populate the live session's lazy plan or artifact caches.
use super::{Failure, HarnessOptions, Options, Result, Test, Timings, publish_reports};
use proverb_codegen::{ImageDefinition, Prepared, UnitRequest, VerifiedProgram};
use proverb_erase::{
    Program,
    chapter13::{Checked13, Entries, Erasure, Policy},
};
use std::collections::BTreeMap;

#[derive(PartialEq)]
enum Selection {
    Unavailable(String),
    Aot,
    Native {
        functions: BTreeMap<String, Vec<u8>>,
        data: BTreeMap<String, ImageDefinition>,
    },
}

fn selection(ir: Program, selected: &[Test]) -> Result<Selection> {
    let verified = VerifiedProgram::new(ir, 1)
        .map_err(|_| Failure::mismatch("projected runtime interface"))?;
    let exports: BTreeMap<_, _> = verified
        .exported_functions()
        .map(|(i, name)| (name, i))
        .collect();
    let roots = selected
        .iter()
        .map(|t| exports.get(t.bridge.as_str()).copied())
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| Failure::mismatch("projected test exports"))?;
    let options = proverb_codegen::Options::model_memory();
    let input = match Prepared::for_roots(verified.interface(), &options, &roots) {
        Ok(input) => input,
        Err(error) => return Ok(Selection::Unavailable(error.to_string())),
    };
    let mut data = BTreeMap::new();
    let Some(units) = UnitRequest::selected_with_data(&verified, &input, |symbol, item| {
        data.insert(symbol, item.definition())
            .is_none()
            .then_some(())
    }) else {
        return Ok(Selection::Aot);
    };
    let mut functions = BTreeMap::new();
    for unit in units {
        let bytes = unit
            .plan()
            .and_then(|plan| plan.pack().ok())
            .ok_or_else(|| Failure::mismatch("projected packed unit"))?;
        if functions.insert(unit.symbol(), bytes).is_some() {
            return Err(Failure::mismatch("projected function symbols"));
        }
    }
    Ok(Selection::Native { functions, data })
}

pub(super) fn verify_projection(
    checked: &Checked13<'_>,
    batch: &Program,
    tests: &[Test],
    flags: &HarnessOptions,
    options: &Options,
    timings: &mut Timings,
) -> Result<()> {
    if flags.list || tests.is_empty() {
        return Ok(());
    }
    let selected: Vec<_> = tests
        .iter()
        .filter(|t| flags.matches(t) && !flags.skip_ignored(t))
        .cloned()
        .collect();
    if selected.is_empty() {
        return Ok(());
    }
    let fns = &checked.program().fns;
    let roots: Vec<_> = super::bridge_indices(&selected, fns.names().map(String::as_str))?
        .into_iter()
        .map(|i| fns[i].0.as_str())
        .collect();
    let (instances, native) = timings.measure("verify-projection", || {
        // A member that only an unselected test calls has an entry in the
        // whole program's tables and none in the projection's. Compare the
        // two with every entry present.
        let policy = Policy {
            entries: Entries::All,
            ..options.erasure()
        };
        let plan = Erasure::new(checked, options.target, policy);
        let (mut whole, mut projected) = plan
            .and_then(|plan| {
                Ok((
                    plan.collect(options.threads)?,
                    plan.collect_roots(&roots, 1)?,
                ))
            })
            .map_err(|_| Failure::mismatch("projected erasure"))?;
        let instances = projected.functions.len();
        publish_reports(&mut whole, tests)?;
        publish_reports(&mut projected, &selected)?;
        let actual = selection(projected, &selected)?;
        if actual != selection(whole, &selected)? {
            return Err(Failure::mismatch("selected runtime closure"));
        }
        Ok((instances, matches!(actual, Selection::Native { .. })))
    })?;
    timings.stages.push(serde_json::json!({
        "stage": "projection-size", "ms": 0.0, "roots": roots.len(),
        "projected": instances, "batch": batch.functions.len(), "native": native
    }));
    Ok(())
}
