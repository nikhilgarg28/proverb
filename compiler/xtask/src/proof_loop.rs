//! Independent comparison of actual typed loop obligations, not source policy
//! or whole-program admission. Callee signatures alone are not trusted proofs.
use crate::proof_plan::{bound, constant, copy, function, lam, moved};
use proverb_core::proof_kernel::{CheckedLogicEnv, Term};
use proverb_core::{Arg, FnDecl, Operand, Place, Program, RVal, Stmt, Ty, TypeParameter};
use serde_json::{Value, json};
use std::{
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Child, Command, Stdio},
};
mod trace;
struct Adapter(Child);
impl Drop for Adapter {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
fn generated(seed: usize) -> (Value, bool) {
    let ty = match seed % 4 {
        0 => Ty::Int(32),
        1 => Ty::Bool,
        2 => Ty::Unit,
        _ => Ty::Param("T".into()),
    };
    let generic = matches!(ty, Ty::Param(_));
    let parameters = if generic {
        vec![TypeParameter {
            name: "T".into(),
            copy: true,
            discard: true,
        }]
    } else {
        vec![]
    };
    let mut caller = function("caller", &ty, Stmt::Skip, true);
    if matches!(ty, Ty::Int(_)) && (seed / 4).is_multiple_of(2) {
        caller
            .typed_postcondition
            .as_mut()
            .unwrap()
            .entry_range_parameters = vec![0];
    }
    if generic {
        let post = caller.typed_postcondition.as_mut().unwrap();
        post.models = vec![ty.clone()];
        post.condition = lam(
            Term::Sort { level: 1 },
            lam(bound(0), lam(bound(1), constant("True"))),
        );
    }
    let k = (seed / 4) % 14;
    let l = format!("L{}", seed % 9);
    let assign = || Stmt::Assign(Place::Loc("current".into()), RVal::Use(copy("input")));
    let exit = || Stmt::Brk(l.clone());
    let again = || Stmt::Cont(l.clone());
    let mut code = vec![Stmt::Var("current".into(), ty.clone()), assign()];
    let mut callee = function("callee", &ty, Stmt::Ret(moved("input"), vec![]), false);
    if !generic && seed.is_multiple_of(2) {
        callee.typed_postcondition = caller.typed_postcondition.clone();
    }
    let inner = match k {
        0 => again(),
        1 => Stmt::Block(vec![assign(), exit()]),
        2 => Stmt::Ite(
            Operand::Bool(true),
            Box::new(Stmt::Block(vec![assign(), again()])),
            Box::new(exit()),
        ),
        3 => Stmt::Loop(
            "nested".into(),
            Box::new(Stmt::Block(vec![assign(), exit()])),
        ),
        4 => Stmt::Block(vec![
            Stmt::Var("temp".into(), ty.clone()),
            Stmt::Assign(Place::Loc("temp".into()), RVal::Use(moved("current"))),
            Stmt::Assign(Place::Loc("current".into()), RVal::Use(moved("temp"))),
            Stmt::End("temp".into()),
            exit(),
        ]),
        5 => Stmt::Block(vec![Stmt::Drop(Place::Loc("current".into())), exit()]),
        6 => {
            code.push(Stmt::Var("untouched".into(), ty.clone()));
            exit()
        }
        7 => Stmt::Brk("missing".into()),
        8 => {
            code.push(Stmt::Var("unavailable".into(), ty.clone()));
            Stmt::Block(vec![
                Stmt::Assign(Place::Loc("unavailable".into()), RVal::Use(copy("input"))),
                exit(),
            ])
        }
        9 if !generic => Stmt::Block(vec![
            Stmt::Assign(
                Place::Loc("current".into()),
                RVal::Call(
                    "callee".into(),
                    vec![Arg::Val(moved("current"))],
                    vec![],
                    vec![],
                ),
            ),
            exit(),
        ]),
        9 => Stmt::Block(vec![assign(), again()]),
        10 => Stmt::Block(vec![exit(), Stmt::Drop(Place::Loc("input".into()))]),
        12 => Stmt::Block(vec![
            Stmt::Var("test".into(), Ty::Bool),
            Stmt::Assign(
                Place::Loc("test".into()),
                if matches!(ty, Ty::Int(_) | Ty::Bool) {
                    RVal::Prim("eq".into(), copy("current"), copy("input"))
                } else {
                    RVal::Use(Operand::Bool(true))
                },
            ),
            Stmt::CaseE(
                copy("test"),
                vec![
                    proverb_core::Arm {
                        variant: "true".into(),
                        binds: vec![],
                        body: Stmt::Block(vec![assign(), exit()]),
                    },
                    proverb_core::Arm {
                        variant: "false".into(),
                        binds: vec![],
                        body: again(),
                    },
                ],
            ),
        ]),
        13 if generic => {
            callee.typed_postcondition = caller.typed_postcondition.clone();
            Stmt::Block(vec![
                Stmt::Assign(
                    Place::Loc("current".into()),
                    RVal::Instance(
                        proverb_core::CallTarget::Function(
                            "callee".into(),
                            vec![ty.clone()],
                            vec![],
                        ),
                        vec![Arg::Val(moved("current"))],
                        vec![],
                        vec![],
                    ),
                ),
                exit(),
            ])
        }
        13 => Stmt::Block(vec![
            Stmt::Assign(
                Place::Loc("current".into()),
                RVal::Call(
                    "callee".into(),
                    vec![Arg::Val(moved("current"))],
                    vec![],
                    vec![],
                ),
            ),
            exit(),
        ]),
        _ => Stmt::Block(vec![
            Stmt::Loop("nested".into(), Box::new(Stmt::Brk("nested".into()))),
            Stmt::Ite(Operand::Bool(false), Box::new(again()), Box::new(exit())),
        ]),
    };
    code.push(Stmt::Loop(l, Box::new(inner)));
    code.push(Stmt::Ret(moved("current"), vec![]));
    caller.body = Some(Stmt::Block(code));
    let mut program: Program = serde_json::from_value(json!({"structs":[],"enums":[],"perms":[],"fns":if generic { vec![] } else { vec![callee.clone()] }})).unwrap();
    if generic && k == 13 {
        program
            .generics
            .functions
            .push(proverb_core::GenericFnDecl {
                parameters: parameters.clone(),
                bounds: vec![],
                equalities: vec![],
                logical: false,
                definition: callee,
            });
    }
    (
        json!({"program":program,"function":caller,"parameters":parameters,"bounds":[],"include_trace":true}),
        ![5, 7, 8].contains(&k),
    )
}
fn rust(request: &Value) -> Result<Value, String> {
    let program: Program =
        serde_json::from_value(request["program"].clone()).map_err(|e| e.to_string())?;
    let f: FnDecl =
        serde_json::from_value(request["function"].clone()).map_err(|e| e.to_string())?;
    let parameters: Vec<TypeParameter> =
        serde_json::from_value(request["parameters"].clone()).map_err(|e| e.to_string())?;
    let bounds: Vec<proverb_core::TraitApplication> =
        serde_json::from_value(request["bounds"].clone()).map_err(|e| e.to_string())?;
    let (ty, goal) = proverb_core::typed_postcondition::obligation_in(
        &program,
        &f,
        f.typed_postcondition.as_ref().unwrap(),
        &parameters,
        &bounds,
    )?;
    let mut env = CheckedLogicEnv::new(program.logical_definitions.clone())?;
    env.check(goal.clone(), Term::Sort { level: 0 })?;
    let mut result = json!({"ok":true,"condition_type":ty,"goal":goal});
    if request["include_trace"] == true {
        result["trace"] = trace::rust(&program, &f, &parameters, &bounds)?;
    }
    Ok(result)
}
fn resource_cases() -> Result<Vec<(Value, bool)>, String> {
    let mut requests = vec![];
    for fixture in [
        include_str!(
            "../../../litmus-core/a-typed-loop-discharges-a-token-proof-at-its-operation.accept.json"
        ),
        include_str!(
            "../../../litmus-core/a-typed-loop-uses-a-token-validation-result.accept.json"
        ),
    ] {
        let fixture: Value = serde_json::from_str(fixture).map_err(|e| e.to_string())?;
        let program = &fixture["program"];
        let function = &program["fns"][0];
        requests.push((json!({
            "program":program, "function":function, "parameters":[], "bounds":[], "include_trace":true
        }), true));
    }
    // Check the range binder at a read of an arbitrary integer argument.
    let body = Stmt::Block(vec![
        Stmt::TokenStep(Box::new(proverb_core::TokenStep::CaptureSnapshot(
            "input".into(),
            Ty::Int(32),
            "observed".into(),
        ))),
        Stmt::Ret(copy("input"), vec![]),
    ]);
    let reader = function(
        "read_range",
        &Ty::Int(32),
        Stmt::Loop("read".into(), Box::new(body)),
        true,
    );
    let program: Program = serde_json::from_value(json!({
        "structs":[], "enums":[], "perms":[], "fns":[reader]
    }))
    .map_err(|e| e.to_string())?;
    requests.push((
        json!({
            "program":program, "function":reader, "parameters":[], "bounds":[], "include_trace":true
        }),
        true,
    ));
    Ok(requests)
}

pub fn compare(root: &Path, count: usize) -> bool {
    let result = (|| -> Result<(usize, usize), String> {
        let mut child = Adapter(
            Command::new(root.join("lean/.lake/build/bin/proof-loop"))
                .current_dir(root.join("lean"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()
                .map_err(|e| format!("build `lake build proof-loop`: {e}"))?,
        );
        let mut input = child.0.stdin.take().unwrap();
        let mut output = BufReader::new(child.0.stdout.take().unwrap());
        let mut requests = (0..count).map(generated).collect::<Vec<_>>();
        requests.extend(resource_cases()?);
        for source in [
            include_str!("../../crates/elab/tests/loop-call-requirement.prvb"),
            include_str!("../../crates/elab/tests/loop-mutable-finals.prvb"),
            include_str!("../../crates/elab/tests/generic-struct-models.prvb"),
            include_str!("../../crates/elab/tests/generic-enum-models.prvb"),
            include_str!("../../crates/elab/tests/generic-enum-matches.prvb"),
            include_str!("../../crates/elab/tests/generic-enum-loops.prvb"),
            include_str!("../../crates/elab/tests/borrowed-enum-proofs.prvb"),
            include_str!("../../crates/elab/tests/enum-arm-move.prvb"),
            include_str!("../../crates/elab/tests/generic-enum-joins.prvb"),
            include_str!("../../crates/elab/tests/generic-overwrite.prvb"),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let elab = proverb_elab::elaborate(&resolved, &checked, 1);
            if resolved.errors() != 0 || checked.errors() != 0 || !elab.diags.is_empty() {
                return Err("source loop fixture did not elaborate".into());
            }
            for f in &elab.program.fns {
                if f.body.is_some() && f.typed_postcondition.is_some() {
                    requests.push((json!({"program":elab.program,"function":f,"parameters":[],"bounds":[],"include_trace":true}), true));
                }
            }
            for g in &elab.program.generics.functions {
                if g.definition.body.is_some() && g.definition.typed_postcondition.is_some() {
                    requests.push((json!({"program":elab.program,"function":g.definition,"parameters":g.parameters,"bounds":g.bounds,"include_trace":true}), true));
                }
            }
        }
        let mut accepted = 0;
        for (seed, (request, expect)) in requests.iter().enumerate() {
            let expect = *expect;
            writeln!(input, "{request}").map_err(|e| e.to_string())?;
            input.flush().map_err(|e| e.to_string())?;
            let mut line = String::new();
            output.read_line(&mut line).map_err(|e| e.to_string())?;
            let mut lean: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            trace::lean(request, &mut lean)?;
            let actual = rust(request);
            if actual.is_ok() != expect
                || lean["ok"] != expect
                || actual.as_ref().is_ok_and(|a| *a != lean)
            {
                let dir = root.join("compiler/target/proof-loop-failure");
                std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
                std::fs::write(
                    dir.join("request.json"),
                    serde_json::to_vec_pretty(&request).unwrap(),
                )
                .map_err(|e| e.to_string())?;
                std::fs::write(
                    dir.join("lean.json"),
                    serde_json::to_vec_pretty(&lean).unwrap(),
                )
                .map_err(|e| e.to_string())?;
                std::fs::write(dir.join("rust.txt"), format!("{actual:?}"))
                    .map_err(|e| e.to_string())?;
                return Err(format!(
                    "loop {seed}: expected {expect}, Rust ok={}, Lean {}; saved comparison",
                    actual.is_ok(),
                    lean["ok"]
                ));
            }
            accepted += usize::from(actual.is_ok());
        }
        Ok((requests.len(), accepted))
    })();
    match result {
        Ok((count, accepted)) => {
            println!(
                "proof loops: {count} requests, {accepted} exact obligations and loop traces, 0 disagreements; source loop/exit replay and whole-program admission are separate checks"
            );
            true
        }
        Err(e) => {
            eprintln!("proof loops: {e}");
            false
        }
    }
}
