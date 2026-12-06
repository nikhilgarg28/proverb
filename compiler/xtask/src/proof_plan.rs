//! Compare requested runtime proof contexts with the independent Lean adapter.
//! This checks core-point reconstruction, not source-to-core preservation.
use proverb_core::proof_kernel::Term;
use proverb_core::typed_postcondition::plan::{self, Step};
use proverb_core::{
    Arg, FnDecl, Operand, Param, Place, Program, RVal, Stmt, Ty, TypedPostcondition,
};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};

struct Adapter(Child);
impl Drop for Adapter {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

pub(super) fn constant(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}
pub(super) fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
pub(super) fn app(f: Term, arg: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    }
}
pub(super) fn bound(index: u32) -> Term {
    Term::Bound { index }
}
pub(super) fn model(ty: &Ty) -> Term {
    match ty {
        Ty::Unit => Term::Constant {
            name: "PUnit".into(),
            levels: vec![1],
        },
        Ty::Bool => constant("Bool"),
        _ => constant("Nat"),
    }
}
pub(super) fn post(ty: &Ty, same: bool) -> TypedPostcondition {
    let m = model(ty);
    let predicate = if same {
        [m.clone(), bound(0), bound(1)].into_iter().fold(
            Term::Constant {
                name: "Eq".into(),
                levels: vec![1],
            },
            app,
        )
    } else {
        constant("True")
    };
    TypedPostcondition {
        entry_range_parameters: vec![],
        entry_range_fields: vec![],
        entry_range_variants: vec![],
        entry_snapshot_groups: vec![],
        body_only: false,
        call_result_snapshot_types: vec![],
        known_snapshot_groups: vec![],
        call_result_snapshots: vec![],
        call_result_snapshot_fields: vec![],
        call_result_snapshot_variants: vec![],
        call_final_snapshots: vec![],
        call_result_range_fields: vec![],
        call_result_range_variants: vec![],
        call_final_range_fields: vec![],
        call_final_range_variants: vec![],
        requirement: None,
        models: vec![],
        snapshots: vec![],
        evidence: vec![],
        proof_arguments: None,
        condition: lam(m.clone(), lam(m, predicate)),
        proof: constant("True.intro"),
    }
}
pub(super) fn function(name: &str, ty: &Ty, body: Stmt, typed: bool) -> FnDecl {
    FnDecl {
        trusted: None,
        intrinsic: None,
        resource_step: false,
        name: name.into(),
        linkage: Default::default(),
        params: vec![Param {
            name: "input".into(),
            ty: ty.clone(),
            mode: proverb_core::Mode::Val,
        }],
        lparams: vec![],
        lresults: vec![],
        needs: vec![],
        needs_p: vec![],
        ret: ty.clone(),
        ret_mode: proverb_core::Mode::Val,
        gives: vec![],
        gives_p: vec![],
        body: Some(body),
        typed_postcondition: typed.then(|| post(ty, name == "identity")),
    }
}
pub(super) fn copy(name: &str) -> Operand {
    Operand::Copy(Place::Loc(name.into()))
}
pub(super) fn moved(name: &str) -> Operand {
    Operand::Move(Place::Loc(name.into()))
}
fn generated(seed: usize) -> Value {
    let ty = match seed % 3 {
        0 => Ty::Int(32),
        1 => Ty::Bool,
        _ => Ty::Unit,
    };
    let identity = function("identity", &ty, Stmt::Ret(moved("input"), vec![]), true);
    let opaque = function("opaque", &ty, Stmt::Ret(moved("input"), vec![]), false);
    let mut code = vec![
        Stmt::Var("current".into(), ty.clone()),
        Stmt::Assign(Place::Loc("current".into()), RVal::Use(copy("input"))),
    ];
    for i in 0..1 + seed % 7 {
        let name = format!("result{i}");
        code.push(Stmt::Var(name.clone(), ty.clone()));
        let callee = if (seed + i).is_multiple_of(2) {
            "identity"
        } else {
            "opaque"
        };
        code.push(Stmt::Assign(
            Place::Loc(name.clone()),
            RVal::Call(
                callee.into(),
                vec![Arg::Val(moved("current"))],
                vec![],
                vec![],
            ),
        ));
        code.push(Stmt::Assign(
            Place::Loc("current".into()),
            RVal::Use(moved(&name)),
        ));
        code.push(Stmt::End(name));
    }
    if ty != Ty::Unit {
        code.push(Stmt::Var("comparison".into(), Ty::Bool));
        code.push(Stmt::Assign(
            Place::Loc("comparison".into()),
            RVal::Prim("eq".into(), copy("input"), copy("current")),
        ));
        code.push(Stmt::Drop(Place::Loc("comparison".into())));
        code.push(Stmt::End("comparison".into()));
    }
    let place = |name: &str| Place::Loc(name.to_owned());
    if seed.is_multiple_of(4) {
        // Compare every boundary across a reborrow and its writebacks.
        code.extend([
            Stmt::Hold("outer".into(), proverb_core::Mode::Mut, place("current")),
            Stmt::Hold("inner".into(), proverb_core::Mode::Mut, place("outer")),
            Stmt::Drop(place("inner")),
            Stmt::Assign(place("inner"), RVal::Use(copy("input"))),
            Stmt::Release("inner".into()),
            Stmt::Release("outer".into()),
        ]);
    }
    if seed % 4 == 1 {
        code.extend([
            Stmt::Hold("reader".into(), proverb_core::Mode::Shr, place("current")),
            Stmt::Hold("other".into(), proverb_core::Mode::Shr, place("current")),
            Stmt::Release("reader".into()),
            Stmt::Release("other".into()),
        ]);
    }
    let invalid = seed.is_multiple_of(11);
    if invalid {
        code.push(Stmt::Drop(Place::Loc("current".into())));
    }
    code.push(Stmt::Ret(moved("current"), vec![]));
    let boundaries = (0..code.len()).collect::<Vec<_>>();
    let caller = function("caller", &ty, Stmt::Block(code), true);
    let program: Program = serde_json::from_value(
        json!({"structs":[],"enums":[],"perms":[],"fns":[identity,opaque,caller.clone()]}),
    )
    .unwrap();
    json!({"program":program,"function":caller,"parameters":[],"bounds":[],"boundaries":boundaries})
}
fn rust(request: &Value) -> Result<Value, String> {
    let parse = |field: &str| {
        request
            .get(field)
            .cloned()
            .ok_or_else(|| format!("missing {field}"))
    };
    let program: Program = serde_json::from_value(parse("program")?).map_err(|e| e.to_string())?;
    let function: FnDecl = serde_json::from_value(parse("function")?).map_err(|e| e.to_string())?;
    let parameters: Vec<proverb_core::TypeParameter> =
        serde_json::from_value(parse("parameters")?).map_err(|e| e.to_string())?;
    let bounds: Vec<proverb_core::TraitApplication> =
        serde_json::from_value(parse("bounds")?).map_err(|e| e.to_string())?;
    let boundaries: Vec<usize> =
        serde_json::from_value(parse("boundaries")?).map_err(|e| e.to_string())?;
    let plan = plan::straight_line(
        &program,
        &function,
        function
            .typed_postcondition
            .as_ref()
            .ok_or("no predicate")?,
        &parameters,
        &bounds,
        &boundaries,
    )?;
    let mut domains = plan.entry_domains.clone();
    let mut points = std::collections::BTreeMap::new();
    for step in &plan.steps {
        match step {
            Step::Intro(domain) => domains.push(domain.clone()),
            Step::Point {
                boundary,
                locals,
                models,
                evidence,
                entry_inputs,
            } => {
                let locals=locals.iter().map(|(name,c)| json!({"name":name,"type":c.ty,"value":c.value,"readable":c.readable,"exclusive_parent":c.exclusive_parent.as_deref()})).collect::<Vec<_>>();
                let models = models
                    .iter()
                    .map(|(n, t)| json!([n, t]))
                    .collect::<Vec<_>>();
                points.insert(*boundary,json!({"boundary":boundary,"domains":domains,"locals":locals,"models":models,"evidence":evidence,"entry_inputs":entry_inputs}));
            }
            _ => {}
        }
    }
    let points = boundaries
        .iter()
        .map(|i| points[i].clone())
        .collect::<Vec<_>>();
    Ok(
        json!({"ok":true,"condition_type":plan.condition_type,"goal":plan.goal,"entry_domains":plan.entry_domains,"points":points}),
    )
}

pub fn compare(root: &Path, count: usize) -> bool {
    let result = (|| -> Result<(usize, usize), String> {
        let mut child = Adapter(
            Command::new(root.join("lean/.lake/build/bin/proof-plan"))
                .current_dir(root.join("lean"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()
                .map_err(|e| {
                    format!(
                        "build the independent adapter with `cd lean && lake build proof-plan`: {e}"
                    )
                })?,
        );
        let mut input = child.0.stdin.take().unwrap();
        let mut output = BufReader::new(child.0.stdout.take().unwrap());
        let mut requests = (0..count).map(generated).collect::<Vec<_>>();
        let mut expectations = (0..count)
            .map(|i| !i.is_multiple_of(11))
            .collect::<Vec<_>>();
        for source in [
            include_str!("../../crates/elab/tests/generic-proof-sequence.prvb"),
            include_str!("../../crates/elab/tests/generic-unfold-equations.prvb"),
            include_str!("../../crates/elab/tests/generic-struct-models.prvb"),
            include_str!("../../crates/elab/tests/generic-record-edit.prvb"),
            include_str!("../../crates/elab/tests/exclusive-field-model.prvb"),
            include_str!("../../crates/elab/tests/shared-permission-tuples.prvb"),
            include_str!("../../crates/elab/tests/shared-match-field.prvb"),
            include_str!("../../crates/elab/tests/generic-enum-models.prvb"),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let elab = proverb_elab::elaborate(&resolved, &checked, 1);
            if resolved.errors() != 0 || checked.errors() != 0 || !elab.diags.is_empty() {
                return Err("source plan fixture did not elaborate".into());
            }
            for g in &elab.program.generics.functions {
                let f = &g.definition;
                let Some(Stmt::Block(code)) = &f.body else {
                    continue;
                };
                if f.typed_postcondition.is_none() {
                    continue;
                }
                requests.push(json!({"program":elab.program,"function":f,"parameters":g.parameters,"bounds":g.bounds,"boundaries":(0..code.len()).collect::<Vec<_>>()}));
                expectations.push(!code.iter().any(|s| {
                    matches!(
                        s,
                        Stmt::Block(_) | Stmt::Ite(..) | Stmt::CaseE(..) | Stmt::Loop(..)
                    )
                }));
            }
        }
        let mut accepted = 0;
        for (i, request) in requests.iter().enumerate() {
            writeln!(input, "{request}").map_err(|e| e.to_string())?;
            input.flush().map_err(|e| e.to_string())?;
            let mut line = String::new();
            output.read_line(&mut line).map_err(|e| e.to_string())?;
            let lean: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            let actual = rust(request);
            let expected = expectations[i];
            if actual.is_ok() != expected || lean["ok"] != expected {
                return Err(format!(
                    "proof plan {i}: expected accept={expected}, Rust {actual:?}, Lean {lean}"
                ));
            }
            let matches = match &actual {
                Ok(actual) => {
                    accepted += 1;
                    actual == &lean
                }
                Err(_) => lean["ok"] == false,
            };
            if !matches {
                let dir = root.join("compiler/target/proof-plan-failure");
                std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
                std::fs::write(dir.join("request.json"), format!("{request}\n"))
                    .map_err(|e| e.to_string())?;
                std::fs::write(dir.join("lean.json"), format!("{lean}\n"))
                    .map_err(|e| e.to_string())?;
                std::fs::write(dir.join("rust.txt"), format!("{actual:?}\n"))
                    .map_err(|e| e.to_string())?;
                return Err(format!(
                    "proof plan {i} disagrees; request/results retained in {}",
                    dir.display()
                ));
            }
        }
        drop(input);
        if !child.0.wait().map_err(|e| e.to_string())?.success() {
            return Err("proof-plan adapter failed".into());
        }
        Ok((requests.len(), accepted))
    })();
    match result {
        Ok((total, accepted)) => {
            println!(
                "proof plans: {total} requests, {accepted} exact contexts compared, 0 disagreements; straight-line represented scalar/struct/generic slice only"
            );
            true
        }
        Err(error) => {
            eprintln!("{error}");
            false
        }
    }
}
