//! Exact-context differential checks for lexical scopes and terminal branches.
//! The reference derives its own runtime plan and checks event proofs with Lean.
use crate::proof_plan::{app, bound, constant, copy, function, lam, model, moved};
use proverb_core::proof_kernel::{CheckedLogicEnv, Term};
use proverb_core::typed_postcondition::control::{
    self, Boundary, Event, EventKind, FactOrigin, Phase,
};
use proverb_core::{Arg, Arm, FnDecl, Place, Program, RVal, Stmt, Ty};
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
fn event(path: &[usize], phase: &str, value: Value) -> Value {
    json!({"boundary":{"path":path,"phase":phase},"event":value})
}
fn site(path: &[usize], phase: &str, id: u32) -> Value {
    event(path, phase, json!({"kind":"site","id":id}))
}
fn equal(m: Term, a: Term, b: Term) -> Term {
    [m, a, b].into_iter().fold(
        Term::Constant {
            name: "Eq".into(),
            levels: vec![1],
        },
        app,
    )
}
fn request(body: Stmt, events: Vec<Value>) -> Value {
    let ty = Ty::Int(32);
    let identity = function("identity", &ty, Stmt::Ret(moved("input"), vec![]), true);
    let caller = function("caller", &ty, body, true);
    let program: Program = serde_json::from_value(
        json!({"structs":[],"enums":[],"perms":[],"fns":[identity,caller.clone()]}),
    )
    .unwrap();
    json!({"program":program,"function":caller,"parameters":[],"bounds":[],"events":events})
}
fn call() -> Stmt {
    Stmt::Assign(
        Place::Loc("current".into()),
        RVal::Call(
            "identity".into(),
            vec![Arg::Val(copy("input"))],
            vec![],
            vec![],
        ),
    )
}
fn ret() -> Stmt {
    Stmt::Ret(copy("input"), vec![])
}

fn generated(seed: usize) -> (Value, bool) {
    let mut expected = true;
    let (mut body, mut events) = match seed % 5 {
        0 => {
            let body = Stmt::Block(vec![
                Stmt::Var("current".into(), Ty::Int(32)),
                Stmt::Block(vec![Stmt::Block(vec![]), call(), Stmt::Skip]),
                ret(),
            ]);
            let events = vec![
                event(&[1], "before", json!({"kind":"enter","parent":0,"scope":1})),
                event(
                    &[1, 0],
                    "before",
                    json!({"kind":"enter","parent":1,"scope":2}),
                ),
                event(&[1, 0], "after", json!({"kind":"leave","scope":2})),
                site(&[1, 1], "before", 1),
                event(
                    &[1, 2],
                    "before",
                    json!({"kind":"exportProof","target":0,"id":3,"type":equal(model(&Ty::Int(32)),bound(1),bound(2)),"proof":bound(0)}),
                ),
                site(&[1, 2], "before", 2),
                event(&[1], "after", json!({"kind":"leave","scope":1})),
                site(&[2], "before", 3),
            ];
            (body, events)
        }
        1 | 2 => {
            let arms = [Stmt::Block(vec![call(), ret()]), Stmt::Block(vec![ret()])];
            let branch = if seed % 5 == 1 {
                Stmt::Ite(
                    proverb_core::Operand::Bool(true),
                    Box::new(arms[0].clone()),
                    Box::new(arms[1].clone()),
                )
            } else {
                Stmt::CaseE(
                    proverb_core::Operand::Bool(false),
                    vec![
                        Arm {
                            variant: "false".into(),
                            binds: vec![],
                            body: arms[0].clone(),
                        },
                        Arm {
                            variant: "true".into(),
                            binds: vec![],
                            body: arms[1].clone(),
                        },
                    ],
                )
            };
            let mut events = vec![];
            for arm in 0..2 {
                events.push(event(
                    &[1, arm],
                    "before",
                    json!({"kind":"enter","parent":0,"scope":arm+1}),
                ));
                events.push(site(&[1, arm, 0], "before", (arm * 2) as u32));
                if arm == 0 {
                    events.push(site(&[1, arm, 1], "before", 1));
                }
            }
            (
                Stmt::Block(vec![Stmt::Var("current".into(), Ty::Int(32)), branch]),
                events,
            )
        }
        3 => {
            let body = Stmt::Block(vec![
                Stmt::Ite(
                    proverb_core::Operand::Bool(false),
                    Box::new(ret()),
                    Box::new(Stmt::Block(vec![Stmt::Skip])),
                ),
                ret(),
            ]);
            (
                body,
                vec![
                    site(&[0, 0], "before", 0),
                    event(
                        &[0, 1],
                        "before",
                        json!({"kind":"enter","parent":0,"scope":1}),
                    ),
                    site(&[0, 1, 0], "before", 1),
                    event(&[0, 1], "after", json!({"kind":"leave","scope":1})),
                    site(&[1], "before", 2),
                ],
            )
        }
        _ => {
            let body = Stmt::Block(vec![Stmt::Block(vec![Stmt::Skip]), ret()]);
            let events = vec![
                event(&[0], "before", json!({"kind":"enter","parent":0,"scope":1})),
                event(
                    &[0, 0],
                    "before",
                    json!({"kind":"proved","id":5,"type":constant("True"),"proof":constant("True.intro")}),
                ),
                event(
                    &[0, 0],
                    "before",
                    json!({"kind":"boundProof","id":6,"type":constant("True"),"proof":constant("True.intro")}),
                ),
                event(
                    &[0, 0],
                    "before",
                    json!({"kind":"boundValue","id":7,"type":constant("Bool"),"value":constant("Bool.true")}),
                ),
                site(&[0, 0], "before", 0),
                event(&[0], "after", json!({"kind":"leave","scope":1})),
                site(&[1], "before", 1),
            ];
            (body, events)
        }
    };
    // A checked reduction equation stays lexical even when its proof term is
    // retained in the kernel telescope. Later call binders shift it hygienically.
    let left = Term::LetE {
        r#type: Box::new(constant("Nat")),
        value: Box::new(bound(0)),
        body: Box::new(bound(0)),
    };
    let refl = [constant("Nat"), bound(0)].into_iter().fold(
        Term::Constant {
            name: "Eq.refl".into(),
            levels: vec![1],
        },
        app,
    );
    events.insert(0,event(&[],"before",json!({"kind":"rewrite","id":101,"model":constant("Nat"),"left":left,"right":bound(0),"proof":refl})));
    // Independent, explicitly counted invalid metadata/proof cases.
    match (seed / 5) % 8 {
        1 => {
            events.push(site(&[99], "before", 99));
            expected = false;
        }
        2 => {
            let first = events
                .iter()
                .find(|e| e["event"]["kind"] == "site")
                .unwrap()
                .clone();
            events.push(first);
            expected = false;
        }
        3 => {
            events.insert(0, event(&[], "before", json!({"kind":"leave","scope":0})));
            expected = false;
        }
        4 => {
            events.insert(0,event(&[],"before",json!({"kind":"proved","id":100,"type":constant("False"),"proof":constant("True.intro")})));
            expected = false;
        }
        5 => {
            events.insert(0,event(&[],"before",json!({"kind":"exportProof","target":99,"id":100,"type":constant("True"),"proof":constant("True.intro")})));
            expected = false;
        }
        6 => {
            events.insert(
                0,
                event(&[], "before", json!({"kind":"enter","parent":1,"scope":2})),
            );
            expected = false;
        }
        7 => {
            events.insert(0,event(&[],"before",json!({"kind":"boundValue","id":100,"type":constant("Bool"),"value":constant("True.intro")})));
            expected = false;
        }
        _ => {}
    }
    // Change the actual nesting and empty-wrapper shape for every seed group,
    // not just the event IDs. Raw addresses must remain exact at each depth.
    for level in 0..1 + (seed / 40) % 10 {
        let padding = (seed / 400 + level) % 5;
        let mut code = vec![Stmt::Skip; padding];
        code.push(body);
        body = Stmt::Block(code);
        for e in &mut events {
            e["boundary"]["path"]
                .as_array_mut()
                .unwrap()
                .insert(0, json!(padding));
        }
    }
    (request(body, events), expected)
}

fn generic(seed: usize) -> (Value, bool) {
    let ty = Ty::Param("T".into());
    let mut function = function(
        "generic",
        &ty,
        Stmt::Block(vec![
            Stmt::Block(vec![Stmt::Skip]),
            Stmt::Ite(
                copy("choose"),
                Box::new(Stmt::Block(vec![
                    Stmt::Var("tmp".into(), ty.clone()),
                    Stmt::Assign(Place::Loc("tmp".into()), RVal::Use(moved("input"))),
                    Stmt::Ret(moved("tmp"), vec![]),
                ])),
                Box::new(Stmt::Block(vec![Stmt::Ret(moved("input"), vec![])])),
            ),
        ]),
        true,
    );
    function.params.push(proverb_core::Param {
        name: "choose".into(),
        mode: proverb_core::Mode::Val,
        ty: Ty::Bool,
    });
    let post = function.typed_postcondition.as_mut().unwrap();
    post.models = vec![ty];
    post.condition = lam(
        Term::Sort { level: 1 },
        lam(
            bound(0),
            lam(constant("Bool"), lam(bound(2), constant("True"))),
        ),
    );
    let mut events = vec![
        event(&[0], "before", json!({"kind":"enter","parent":0,"scope":1})),
        event(
            &[0, 0],
            "before",
            json!({"kind":"boundProof","id":4,"type":constant("True"),"proof":constant("True.intro")}),
        ),
        site(&[0, 0], "before", 0),
        event(&[0], "after", json!({"kind":"leave","scope":1})),
        site(&[1], "before", 1),
        site(&[1, 0, 2], "before", 2),
        site(&[1, 1, 0], "before", 3),
    ];
    let expected = !seed.is_multiple_of(3);
    if !expected {
        events.push(event(
            &[1, 0, 2],
            "before",
            json!({"kind":"proved","id":7,"type":constant("True"),"proof":bound(1)}),
        ));
    }
    let program: Program =
        serde_json::from_value(json!({"structs":[],"enums":[],"perms":[],"fns":[]})).unwrap();
    (
        json!({"program":program,"function":function,"parameters":[{"name":"T","copy":false,"discard":false}],"bounds":[],"events":events}),
        expected,
    )
}

fn nested_guard(transitive: bool) -> Value {
    let mut code = vec![
        Stmt::Var("current".into(), Ty::Int(32)),
        call(),
        Stmt::Var("unrelated".into(), Ty::Bool),
        Stmt::Assign(
            Place::Loc("unrelated".into()),
            RVal::Prim("eq".into(), copy("input"), copy("input")),
        ),
        Stmt::Var("test".into(), Ty::Bool),
        Stmt::Assign(
            Place::Loc("test".into()),
            RVal::Prim("lt".into(), copy("input"), proverb_core::Operand::Nat(7)),
        ),
    ];
    let condition = if transitive {
        code.push(Stmt::Var("flipped".into(), Ty::Bool));
        code.push(Stmt::Assign(
            Place::Loc("flipped".into()),
            RVal::Prim(
                "eq".into(),
                copy("test"),
                proverb_core::Operand::Bool(false),
            ),
        ));
        copy("flipped")
    } else {
        copy("test")
    };
    code.push(Stmt::Ite(condition, Box::new(ret()), Box::new(Stmt::Skip)));
    request(
        Stmt::Block(vec![Stmt::Block(code), ret()]),
        vec![
            event(&[0], "before", json!({"kind":"enter","parent":0,"scope":1})),
            site(&[0], "after", 1),
            event(&[0], "after", json!({"kind":"leave","scope":1})),
            site(&[1], "before", 2),
        ],
    )
}

fn parse_event(value: &Value) -> Result<Event, String> {
    let at = &value["boundary"];
    let e = &value["event"];
    let n = |field: &str| {
        e[field]
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| format!("missing {field}"))
    };
    let t =
        |field: &str| serde_json::from_value::<Term>(e[field].clone()).map_err(|e| e.to_string());
    Ok(Event {
        boundary: Boundary {
            path: serde_json::from_value(at["path"].clone()).map_err(|e| e.to_string())?,
            phase: match at["phase"].as_str() {
                Some("before") => Phase::Before,
                Some("after") => Phase::After,
                _ => return Err("unknown boundary phase".into()),
            },
        },
        kind: match e["kind"].as_str() {
            Some("enter") => EventKind::Enter {
                parent: n("parent")?,
                scope: n("scope")?,
            },
            Some("leave") => EventKind::Leave(n("scope")?),
            Some("site") => EventKind::Site(n("id")?),
            Some("proved") => EventKind::Proved {
                id: n("id")?,
                ty: t("type")?,
                proof: t("proof")?,
            },
            Some("boundProof") => EventKind::BoundProof {
                id: n("id")?,
                ty: t("type")?,
                proof: t("proof")?,
            },
            Some("boundValue") => EventKind::BoundValue {
                id: n("id")?,
                ty: t("type")?,
                value: t("value")?,
            },
            Some("exportProof") => EventKind::ExportProof {
                target: n("target")?,
                id: n("id")?,
                ty: t("type")?,
                proof: t("proof")?,
            },
            Some("rewrite") => EventKind::Rewrite {
                id: n("id")?,
                model: t("model")?,
                left: t("left")?,
                right: t("right")?,
                proof: t("proof")?,
            },
            _ => return Err("unknown source event".into()),
        },
    })
}
fn conditional_cases() -> Vec<(Value, bool)> {
    let body = Stmt::Block(vec![
        Stmt::Var("current".into(), Ty::Int(32)),
        call(),
        ret(),
    ]);
    let template = request(body, vec![site(&[1], "before", 0), site(&[2], "before", 1)]);
    let result_equals_input = equal(model(&Ty::Int(32)), bound(1), bound(2));
    let truth = constant("True");
    let falsity = constant("False");
    let reduced = app(
        lam(Term::Sort { level: 0 }, bound(0)),
        result_equals_input.clone(),
    );
    let nat = constant("Nat");
    let cases = [
        (
            1,
            Some(&result_equals_input),
            Some(&reduced),
            &result_equals_input,
            true,
        ),
        (
            1,
            Some(&result_equals_input),
            None,
            &result_equals_input,
            true,
        ),
        (
            0,
            Some(&result_equals_input),
            None,
            &result_equals_input,
            false,
        ),
        (
            1,
            None,
            Some(&result_equals_input),
            &result_equals_input,
            true,
        ),
        (1, None, None, &truth, false),
        (1, Some(&truth), Some(&falsity), &truth, false),
        (1, Some(&truth), None, &falsity, false),
        (1, Some(&falsity), None, &falsity, true),
        (1, Some(&nat), None, &truth, false),
        (2, Some(&truth), None, &truth, false),
    ];
    let mut requests = Vec::new();
    let mut add = |site: u32,
                   written: Option<&Term>,
                   expected: Option<&Term>,
                   goal: &Term,
                   body: Term,
                   valid: bool| {
        let mut request = template.clone();
        request["conditional"] =
            json!({"site":site,"written":written,"expected":expected,"goal":goal,"body":body});
        requests.push((request, valid));
    };
    for (site, written, expected, goal, valid) in cases {
        add(site, written, expected, goal, bound(0), valid);
    }

    // The result appears after the call. Inside the continuation, its indices
    // shift past the new proof binder. Ordinary And elimination uses that binder.
    let pair = app(
        app(constant("And"), result_equals_input.clone()),
        truth.clone(),
    );
    let under_hypothesis = equal(model(&Ty::Int(32)), bound(2), bound(3));
    for (helper, valid) in [("And.left", true), ("And.right", false)] {
        let proof = [under_hypothesis.clone(), truth.clone(), bound(0)]
            .into_iter()
            .fold(constant(helper), app);
        add(1, None, Some(&pair), &result_equals_input, proof, valid);
    }
    requests
}

fn rust(request: &Value) -> Result<Value, String> {
    let program: Program =
        serde_json::from_value(request["program"].clone()).map_err(|e| e.to_string())?;
    let function: FnDecl =
        serde_json::from_value(request["function"].clone()).map_err(|e| e.to_string())?;
    let parameters = serde_json::from_value::<Vec<_>>(request["parameters"].clone())
        .map_err(|e| e.to_string())?;
    let bounds =
        serde_json::from_value::<Vec<_>>(request["bounds"].clone()).map_err(|e| e.to_string())?;
    let events = request["events"]
        .as_array()
        .ok_or("missing events")?
        .iter()
        .map(parse_event)
        .collect::<Result<Vec<_>, _>>()?;
    let points = events
        .iter()
        .map(|e| e.boundary.clone())
        .collect::<Vec<_>>();
    let plan = control::derive(
        &program,
        &function,
        function
            .typed_postcondition
            .as_ref()
            .ok_or("missing predicate")?,
        &parameters,
        &bounds,
        &points,
    )?;
    let environment = CheckedLogicEnv::new(program.logical_definitions.clone())?;
    let (kernel, source_points, edges) = match request.get("join_mode").and_then(Value::as_str) {
        None => {
            let p = control::with_events(environment, plan, &events)?;
            if let Some(check) = request.get("conditional") {
                let point = p
                    .points
                    .iter()
                    .find(|p| Some(u64::from(p.id)) == check["site"].as_u64())
                    .ok_or("missing conditional proof site")?;
                let decode = |name: &str| {
                    serde_json::from_value::<Option<Term>>(check[name].clone())
                        .map_err(|e| e.to_string())
                };
                let mut env = CheckedLogicEnv::new(program.logical_definitions.clone())?;
                let proof = point.conditional_proof(
                    &mut env,
                    decode("written")?.as_ref(),
                    decode("expected")?.as_ref(),
                    &decode("goal")?.ok_or("missing goal")?,
                    decode("body")?.ok_or("missing body")?,
                )?;
                return Ok(json!({"ok":true,"conditional":proof}));
            }
            (p.kernel, p.points, None)
        }
        Some(mode @ ("common" | "persistent")) => {
            if request.get("conditional").is_some() {
                return Err("conditional request needs a path site".into());
            }
            let p = if mode == "common" {
                proverb_core::typed_postcondition::join::with_common_events(
                    environment,
                    plan,
                    &events,
                )?
            } else {
                proverb_core::typed_postcondition::join::with_persistent_events(
                    environment,
                    plan,
                    &events,
                )?
            };
            let (points, edges): (Vec<_>, Vec<_>) =
                p.points.into_iter().map(|p| (p.point, p.edges)).unzip();
            (p.kernel, points, Some(edges))
        }
        Some(_) => return Err("unsupported join mode".into()),
    };
    let points=source_points.iter().enumerate().map(|(index,p)|{
        let s=&p.state;
        let locals=s.locals.iter().map(|(n,c)|json!({"name":n,"type":c.ty,"value":c.value,"readable":c.readable,"exclusive_parent":c.exclusive_parent.as_deref()})).collect::<Vec<_>>();
        let models=s.models.iter().map(|(n,t)|json!([n,t])).collect::<Vec<_>>();
        let facts=p.source.facts.iter().map(|f|{
            let origin=match &f.origin{FactOrigin::Runtime{origin,..}=>json!({"kind":"runtime","category":match origin {control::Origin::EntryRequirement=>"requirement",control::Origin::CallGuarantee=>"call",control::Origin::ResourceProof(_)=>"resource",control::Origin::ResourceSnapshotRange=>"resourceRange",control::Origin::ComparisonFacts=>"comparison",control::Origin::BranchGuard(_)=>"guard",control::Origin::EnumGuard(_)=>"enumGuard",_=>"invalid"}}),FactOrigin::JoinValue(site,name)=>json!({"kind":"joinValue","site":site,"name":name}),FactOrigin::Named(id)=>json!({"kind":"named","id":id}),FactOrigin::NamedValue(id)=>json!({"kind":"namedValue","id":id}),FactOrigin::Anonymous(id)=>json!({"kind":"anonymous","id":id})};
            json!({"origin":origin,"owner":f.owner,"type":f.ty,"proof":f.proof})
        }).collect::<Vec<_>>();
        let rewrites=p.source.rewrites.iter().map(|r|json!({"id":r.id,"owner":r.owner,"model":r.model,"left":r.left,"right":r.right,"proof":r.proof})).collect::<Vec<_>>();
        let mut point=json!({"id":p.id,"state":{"domains":s.domains,"locals":locals,"models":models,"evidence":s.evidence,"entry_inputs":s.entry_inputs},"scopes":p.source.scopes,"facts":facts,"rewrites":rewrites});
        if let Some(edges)=&edges {point["predecessors"]=json!(edges[index].iter().map(|e|json!({"domains":e.domains,"arguments":e.arguments})).collect::<Vec<_>>());}
        point
    }).collect::<Vec<_>>();
    Ok(json!({"ok":true,"condition_type":kernel.condition_type,"goal":kernel.goal,"points":points}))
}

fn common(seed: usize) -> (Value, bool) {
    let assign = || Stmt::Assign(Place::Loc("current".into()), RVal::Use(copy("input")));
    let (a, b, expected) = match seed % 5 {
        0 => (Stmt::Skip, Stmt::Skip, true),
        1 => (assign(), assign(), true),
        2 => (call(), call(), false),
        3 => (
            assign(),
            Stmt::Assign(
                Place::Loc("current".into()),
                RVal::Use(proverb_core::Operand::Nat(0)),
            ),
            false,
        ),
        _ => (Stmt::Skip, Stmt::Skip, true),
    };
    let mut a = Stmt::Block(vec![a]);
    let mut b = Stmt::Block(vec![b]);
    for _ in 0..seed / 5 % 8 {
        a = Stmt::Block(vec![Stmt::Skip, a]);
        b = Stmt::Block(vec![b, Stmt::Skip]);
    }
    let branch = Stmt::Ite(proverb_core::Operand::Bool(true), Box::new(a), Box::new(b));
    let body = Stmt::Block(vec![
        Stmt::Var("current".into(), Ty::Int(32)),
        branch,
        ret(),
    ]);
    let mut req = request(body, vec![site(&[2], "before", 0)]);
    req["join_mode"] = json!(if seed % 17 == 16 { "invalid" } else { "common" });
    (req, expected && seed % 17 != 16)
}

fn persistent(seed: usize) -> (Value, bool) {
    let value = |n| {
        Stmt::Assign(
            Place::Loc("current".into()),
            RVal::Use(proverb_core::Operand::Nat(n)),
        )
    };
    let mut yes = value(7);
    let mut no = value(9);
    for _ in 0..seed % 6 {
        yes = Stmt::Block(vec![Stmt::Skip, yes]);
        no = Stmt::Block(vec![no, Stmt::Skip]);
    }
    let body = Stmt::Block(vec![
        Stmt::Var("current".into(), Ty::Int(32)),
        Stmt::Ite(
            proverb_core::Operand::Bool(seed.is_multiple_of(2)),
            Box::new(yes),
            Box::new(no),
        ),
        value(if seed.is_multiple_of(3) { 7 } else { 11 }),
        Stmt::Assign(
            Place::Loc("current".into()),
            RVal::Call(
                "identity".into(),
                vec![Arg::Val(copy("current"))],
                vec![],
                vec![],
            ),
        ),
        Stmt::Ret(copy("current"), vec![]),
    ]);
    let mut events = vec![
        site(&[2], "before", 10),
        site(&[3], "before", 11),
        site(&[4], "before", 12),
    ];
    let valid = seed % 9 != 8;
    if !valid {
        events.insert(1,event(&[2],"before",json!({"kind":"boundProof","id":44,"type":constant("False"),"proof":constant("True.intro")})));
    }
    let mut r = request(body, events);
    r["join_mode"] = json!("persistent");
    (r, valid)
}

fn resource_continuations() -> [(Value, bool); 2] {
    let fixture: Value = serde_json::from_str(include_str!(
        "../../../litmus-core/a-resource-proof-retains-its-captured-value-after-assignment.accept.json"
    )).unwrap();
    let program = &fixture["program"];
    let function = &program["fns"][0];
    let truth = constant("Bool.true");
    let boolean = constant("Bool");
    [true, false].map(|valid| {
        let right = if valid {
            truth.clone()
        } else {
            constant("Bool.false")
        };
        let witness = event(
            &[8],
            "before",
            json!({
                "kind":"boundProof", "id":7,
                "type":equal(boolean.clone(), truth.clone(), right), "proof":bound(0)
            }),
        );
        (
            json!({
                "program":program, "function":function, "parameters":[], "bounds":[],
                "events":[site(&[7], "before", 0), witness, site(&[8], "before", 1)],
                "join_mode":"persistent"
            }),
            valid,
        )
    })
}

pub fn compare(root: &Path, count: usize) -> bool {
    let result = (|| -> Result<(usize, usize), String> {
        let mut child=Adapter(Command::new(root.join("lean/.lake/build/bin/proof-control")).current_dir(root.join("lean")).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().map_err(|e|format!("build the independent adapter with `cd lean && lake build proof-control`: {e}"))?);
        let mut input = child.0.stdin.take().unwrap();
        let mut output = BufReader::new(child.0.stdout.take().unwrap());
        let mut requests = (0..count).map(generated).collect::<Vec<_>>();
        fn returns(code: &Stmt, path: &mut Vec<usize>, out: &mut Vec<Value>) {
            match code {
                Stmt::Ret(..) => out.push(site(path, "before", out.len() as u32)),
                Stmt::Block(statements) => {
                    for (index, code) in statements.iter().enumerate() {
                        path.push(index);
                        returns(code, path, out);
                        path.pop();
                    }
                }
                Stmt::CaseE(_, arms) => {
                    for (index, arm) in arms.iter().enumerate() {
                        path.push(index);
                        returns(&arm.body, path, out);
                        path.pop();
                    }
                }
                Stmt::Ite(_, yes, no) => {
                    for (index, code) in [yes, no].into_iter().enumerate() {
                        path.push(index);
                        returns(code, path, out);
                        path.pop();
                    }
                }
                _ => {}
            }
        }
        // Sample source return contexts across enum dispatch and open record edits.
        for source in [
            include_str!("../../crates/elab/tests/generic-enum-matches.prvb"),
            include_str!("../../crates/elab/tests/open-record-branch.prvb"),
            include_str!("../../crates/elab/tests/open-record-comparison.prvb"),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
            if resolved.errors() != 0 || checked.errors() != 0 || !elaborated.diags.is_empty() {
                return Err("proof control comparison source did not elaborate".into());
            }
            for (function, parameters, bounds) in elaborated
                .program
                .fns
                .iter()
                .map(|f| (f, &[][..], &[][..]))
                .chain(
                    elaborated
                        .program
                        .generics
                        .functions
                        .iter()
                        .map(|g| (&g.definition, g.parameters.as_slice(), g.bounds.as_slice())),
                )
            {
                if function.typed_postcondition.is_none() {
                    continue;
                }
                let Some(body) = &function.body else {
                    continue;
                };
                let mut events = vec![];
                returns(body, &mut vec![], &mut events);
                if events.len() > 1 {
                    requests.push((json!({"program":elaborated.program,"function":function,"parameters":parameters,"bounds":bounds,"events":events}),true));
                } else if events.len() == 1 {
                    requests.push((json!({"program":elaborated.program,"function":function,"parameters":parameters,"bounds":bounds,"events":events,"join_mode":"persistent"}),true));
                }
            }
        }
        requests.extend(conditional_cases());
        requests.extend(resource_continuations());
        requests.extend((0..3).map(generic));
        requests.extend((0..count / 2).map(common));
        requests.extend((0..count / 2).map(persistent));
        let sample: Value =
            serde_json::from_str(include_str!("proof_control_persistent.json")).unwrap();
        requests.push((sample.clone(), true));
        let mut wrong = sample;
        wrong["events"][1]["event"]["proof"] = json!(constant("True.intro"));
        requests.push((wrong, false));
        requests.extend((0..count / 2).map(|i| {
            let (mut r, _) = common(i);
            r["join_mode"] = json!("persistent");
            (r, true)
        }));
        requests.extend([false, true].map(|transitive| (nested_guard(transitive), true)));
        requests.push((
            request(
                Stmt::Block(vec![
                    Stmt::Ite(
                        proverb_core::Operand::Bool(true),
                        Box::new(Stmt::Skip),
                        Box::new(Stmt::Skip),
                    ),
                    ret(),
                ]),
                vec![site(&[1], "before", 0)],
            ),
            false,
        ));
        requests.push((
            request(
                Stmt::Loop("L".into(), Box::new(Stmt::Cont("L".into()))),
                vec![site(&[0], "before", 0)],
            ),
            false,
        ));
        let mut accepted = 0;
        for (i, (request, expected)) in requests.iter().enumerate() {
            writeln!(input, "{request}").map_err(|e| e.to_string())?;
            input.flush().map_err(|e| e.to_string())?;
            let mut line = String::new();
            output.read_line(&mut line).map_err(|e| e.to_string())?;
            let lean: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            let actual = rust(request);
            if actual.is_ok() != *expected
                || lean["ok"] != *expected
                || actual.as_ref().is_ok_and(|v| v != &lean)
            {
                let dir = root.join("compiler/target/proof-control-failure");
                std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
                for (name, value) in [
                    ("request.json", request.clone()),
                    ("lean.json", lean.clone()),
                    (
                        "rust.json",
                        actual.clone().unwrap_or_else(|e| json!({"error":e})),
                    ),
                ] {
                    std::fs::write(
                        dir.join(name),
                        serde_json::to_string_pretty(&value).unwrap(),
                    )
                    .map_err(|e| e.to_string())?;
                }
                return Err(format!(
                    "proof control {i}: expected accept={expected}, Rust accept={}, Lean accept={}; request/results retained in {}",
                    actual.is_ok(),
                    lean["ok"],
                    dir.display()
                ));
            }
            accepted += usize::from(*expected);
        }
        drop(input);
        if !child.0.wait().map_err(|e| e.to_string())?.success() {
            return Err("proof-control adapter failed".into());
        }
        Ok((requests.len(), accepted))
    })();
    match result {
        Ok((total, accepted)) => {
            println!(
                "proof control: {total} requests, {accepted} exact results compared, 0 disagreements; conditional proof terms at reconstructed sites, lexical scopes, terminal Boolean/enum branches, Boolean/enum value joins and persistent straight continuations; later forks and loops explicitly unsupported"
            );
            true
        }
        Err(e) => {
            eprintln!("{e}");
            false
        }
    }
}
