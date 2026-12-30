//! Differential check for collecting only selected report bridges.
//! Use fresh verification state on both sides. Comparing every body must
//! not populate the live session's lazy plan or artifact caches.
use super::{Failure, Options, Result, Test, Timings, publish_reports};
use proverb_codegen::{ImageDefinition, Prepared, Unit, UnitRequest, VerifiedProgram};
use proverb_erase::{
    Program,
    chapter13::{Checked13, Entries, Erasure, Policy, Roots},
};
use std::collections::BTreeMap;

#[derive(PartialEq)]
enum Selection {
    Unavailable(String),
    Aot,
    Native {
        functions: BTreeMap<String, Unit>,
        data: BTreeMap<String, ImageDefinition>,
    },
}

fn selection(ir: Program, selected: &[&Test]) -> Result<Selection> {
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
        let plan = (unit.plan()).ok_or_else(|| Failure::mismatch("projected unit"))?;
        if functions.insert(unit.symbol(), plan.unit()).is_some() {
            return Err(Failure::mismatch("projected function symbols"));
        }
    }
    Ok(Selection::Native { functions, data })
}

pub(crate) fn verify_projection(
    checked: &Checked13<'_>,
    linked: &Program,
    tests: &[&Test],
    roots: &Roots,
    options: &Options,
    timings: &mut Timings,
) -> Result<()> {
    if tests.is_empty() {
        return Ok(());
    }
    let sizes = timings.measure("verify-projection", || {
        // A member that only an unselected test calls has an entry in the
        // whole program's tables and none in the projection's. Compare the
        // two with every entry present.
        let policy = Policy {
            entries: Entries::All,
            ..options.erasure()
        };
        let plan = Erasure::new(checked, options.target, policy);
        let projected = plan.and_then(|plan| Ok((plan.collect_roots(roots, 1)?, plan)));
        let Ok((mut projected, plan)) = projected else {
            return Err(Failure::mismatch("projected erasure"));
        };
        // A function that these tests do not reach may be one that cannot
        // be translated.
        let Ok(mut whole) = plan.collect(options.threads) else {
            return Ok(None);
        };
        let batch = whole.functions.len();
        publish_reports(&mut whole, tests)?;
        publish_reports(&mut projected, tests)?;
        let actual = selection(projected, tests)?;
        if actual != selection(whole, tests)? {
            return Err(Failure::mismatch("selected runtime closure"));
        }
        Ok(Some((batch, matches!(actual, Selection::Native { .. }))))
    })?;
    if let Some((batch, native)) = sizes {
        timings.stages.push(serde_json::json!({
            "stage": "projection-size", "ms": 0.0, "roots": tests.len(),
            "projected": linked.functions.len(), "batch": batch, "native": native
        }));
    }
    Ok(())
}
