//! Compare lexical fact lifetime in the legacy arithmetic path with Lean.
use proverb_core::source_fact_scope::{self, Code};
use proverb_core::*;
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
fn copy(n: &str) -> Operand {
    Operand::Copy(Place::Loc(n.into()))
}
fn v(n: &str) -> Term {
    Term::Var(n.into())
}
fn eq(a: Term, b: Term) -> Term {
    Term::App(
        Box::new(Term::App(Box::new(Term::Const("eq".into())), Box::new(a))),
        Box::new(b),
    )
}
fn leaf(s: Stmt) -> Code {
    Code::Leaf(s)
}
fn ret() -> Code {
    leaf(Stmt::Ret(Operand::Unit, vec![]))
}
fn prove(t: Term) -> Code {
    leaf(Stmt::Prove(t))
}
fn scope(id: u32, body: Code) -> Code {
    Code::Scope(id, Box::new(body))
}
fn block(body: Vec<Code>) -> Code {
    Code::Block(body)
}
fn branch(c: Operand, yes: Code, no: Code) -> Code {
    Code::Ite(c, Box::new(yes), Box::new(no))
}
fn assertion() -> Code {
    leaf(Stmt::Assert(copy("c")))
}
fn learn() -> Code {
    leaf(Stmt::Assign(
        Place::Loc("x".into()),
        RVal::Call("keep".into(), vec![Arg::Val(copy("n"))], vec![], vec![]),
    ))
}
fn program(code: &Code) -> Program {
    serde_json::from_value(json!({"structs":[],"enums":[],"perms":[],"fns":[
        {"name":"keep","params":[{"name":"n","mode":"Val","ty":{"Int":32}}],"lparams":[],"needs":[],"needs_p":[],"ret":{"Int":32},"gives":[],"gives_p":[eq(v("result"),v("n"))],"body":Stmt::Ret(copy("n"),vec![])},
        {"name":"test","params":[{"name":"n","mode":"Val","ty":{"Int":32}},{"name":"c","mode":"Val","ty":"Bool"},{"name":"b","mode":"Val","ty":"Bool"}],"lparams":[],"needs":[],"needs_p":[],"ret":"Unit","gives":[],"gives_p":[],"body":code.erase()}
    ]})).unwrap()
}
// Preserve the raw Block footprint while encoding Lean's right-associated Seq.
fn wire(code: &Code) -> Value {
    match code {
        Code::Leaf(Stmt::Assert(o)) => json!({"Assert":o}),
        Code::Leaf(s) => json!({"Leaf":s}),
        Code::Located(_, b) => wire(b),
        Code::Scope(id, b) => json!({"Scope":[id,wire(b)]}),
        Code::Loop(label, b) => json!({"Loop":[label,wire(b)]}),
        Code::Open(..) => unreachable!("the generator makes no destructure"),
        Code::Block(children) => match children.as_slice() {
            [] => json!({"Leaf":"Skip"}),
            [one] => wire(one),
            [first, rest @ ..] => json!({"Seq":[wire(first),wire(&Code::Block(rest.to_vec()))]}),
        },
        Code::Ite(o, a, b) => {
            json!({"Case":[o,[{"variant":"true","binds":[],"body":wire(a)},{"variant":"false","binds":[],"body":wire(b)}]]})
        }
        Code::CasePlace(m, p, arms) => {
            json!({"CasePlace":[m,p,arms.iter().map(|a|json!({"variant":a.variant,"binds":a.binds,"body":wire(&a.body)})).collect::<Vec<_>>()]})
        }
        Code::Case(o, arms) => {
            json!({"Case":[o,arms.iter().map(|a|json!({"variant":a.variant,"binds":a.binds,"body":wire(&a.body)})).collect::<Vec<_>>()]})
        }
    }
}
fn generated(seed: usize) -> (Code, bool) {
    let rel = eq(v("x"), v("n"));
    let (mut code, expected) = match seed % 12 {
        0 => (
            block(vec![
                leaf(Stmt::Var("x".into(), Ty::Int(32))),
                scope(1, learn()),
                prove(rel),
                ret(),
            ]),
            false,
        ),
        1 => (
            block(vec![
                leaf(Stmt::Var("x".into(), Ty::Int(32))),
                learn(),
                scope(1, prove(rel.clone())),
                prove(rel),
                ret(),
            ]),
            true,
        ),
        2 => (
            block(vec![scope(1, assertion()), prove(v("c")), ret()]),
            false,
        ),
        3 => (
            block(vec![
                scope(1, block(vec![assertion(), prove(v("c"))])),
                ret(),
            ]),
            true,
        ),
        4 => (
            block(vec![
                scope(1, branch(copy("c"), leaf(Stmt::Skip), leaf(Stmt::Abort))),
                prove(v("c")),
                ret(),
            ]),
            true,
        ),
        5 => (
            block(vec![
                branch(copy("b"), scope(1, assertion()), scope(2, assertion())),
                prove(v("c")),
                ret(),
            ]),
            false,
        ),
        6 => (
            block(vec![
                branch(copy("b"), assertion(), assertion()),
                prove(v("c")),
                ret(),
            ]),
            true,
        ),
        7 => (
            block(vec![
                assertion(),
                branch(copy("b"), scope(1, prove(v("c"))), scope(2, prove(v("c")))),
                prove(v("c")),
                ret(),
            ]),
            true,
        ),
        8 => (
            block(vec![
                Code::Loop(
                    "L".into(),
                    Box::new(scope(
                        1,
                        block(vec![assertion(), leaf(Stmt::Brk("L".into()))]),
                    )),
                ),
                prove(v("c")),
                ret(),
            ]),
            false,
        ),
        9 => (
            block(vec![
                assertion(),
                Code::Loop(
                    "L".into(),
                    Box::new(scope(
                        1,
                        branch(
                            copy("b"),
                            leaf(Stmt::Cont("L".into())),
                            leaf(Stmt::Brk("L".into())),
                        ),
                    )),
                ),
                prove(v("c")),
                ret(),
            ]),
            true,
        ),
        10 => (scope(1, scope(1, ret())), false),
        _ => (block(vec![ret(), prove(Term::Bool(false))]), false),
    };
    // Vary actual control shape, scope depths, no-op padding and branch order.
    // These are not repetitions obtained merely by renaming a seed.
    for level in 0..seed / 12 % 9 {
        code = scope(
            10 + level as u32,
            block(
                vec![leaf(Stmt::Skip); 1 + seed % 4]
                    .into_iter()
                    .chain([code])
                    .collect(),
            ),
        );
    }
    if seed.is_multiple_of(3) {
        fn cases(code: Code) -> Code {
            match code {
                Code::Ite(o, a, b) => Code::Case(
                    o,
                    vec![
                        source_fact_scope::Case {
                            variant: "false".into(),
                            binds: vec![],
                            body: cases(*b),
                        },
                        source_fact_scope::Case {
                            variant: "true".into(),
                            binds: vec![],
                            body: cases(*a),
                        },
                    ],
                ),
                Code::Block(cs) => block(cs.into_iter().map(cases).collect()),
                Code::Scope(id, b) => scope(id, cases(*b)),
                Code::Loop(id, b) => Code::Loop(id, Box::new(cases(*b))),
                other => other,
            }
        }
        code = cases(code);
    }
    (code, expected)
}
fn generic_case(seed: usize) -> (Program, source_fact_scope::Declaration, Code, Value, bool) {
    let (mut code, expected) = generated(seed);
    let mode = seed % 3;
    let parameter = if mode == 1 { "A" } else { "T" };
    fn calls(code: &mut Code, parameter: &str) {
        match code {
            Code::Leaf(Stmt::Assign(place, RVal::Call(name, args, ls, gs))) if name == "keep" => {
                let place = place.clone();
                let target =
                    CallTarget::Function(name.clone(), vec![Ty::Param(parameter.into())], vec![]);
                *code = leaf(Stmt::Assign(
                    place,
                    RVal::Instance(target, args.clone(), ls.clone(), gs.clone()),
                ));
            }
            Code::Block(ss) => ss.iter_mut().for_each(|s| calls(s, parameter)),
            Code::Scope(_, b) | Code::Located(_, b) | Code::Loop(_, b) => calls(b, parameter),
            Code::Ite(_, a, b) => {
                calls(a, parameter);
                calls(b, parameter);
            }
            Code::Case(_, arms) | Code::CasePlace(_, _, arms) => {
                arms.iter_mut().for_each(|a| calls(&mut a.body, parameter))
            }
            _ => {}
        }
    }
    calls(&mut code, parameter);
    let mut p = program(&code);
    let definition = p.fns.pop().unwrap();
    let keep = p.fns.pop().unwrap();
    let generic = |definition, parameters| GenericFnDecl {
        definition,
        parameters,
        bounds: vec![],
        equalities: vec![],
        logical: false,
    };
    let parameter = |name: &str| TypeParameter {
        name: name.into(),
        copy: false,
        discard: true,
    };
    p.generics
        .functions
        .push(generic(keep, vec![parameter("K")]));
    let (target, wire) = match mode {
        0 => {
            p.generics
                .functions
                .push(generic(definition, vec![parameter("T")]));
            (
                source_fact_scope::Declaration::Function(1),
                json!({"kind":"function","index":1}),
            )
        }
        1 | 2 => {
            let member = generic(definition, vec![]);
            let mut tr: TraitDecl = serde_json::from_value(
                json!({"name":"Choice","parameters":[parameter("A")],"members":[member.clone()]}),
            )
            .unwrap();
            if mode == 1 {
                p.generics.traits.push(tr);
                (
                    source_fact_scope::Declaration::TraitMember {
                        declaration: 0,
                        member: 0,
                    },
                    json!({"kind":"traitMember","declaration":0,"member":0}),
                )
            } else {
                tr.members[0].definition.body = None;
                p.generics.traits.push(tr);
                p.generics.impls.push(serde_json::from_value(json!({"name":"ArrayChoice","parameters":[parameter("T")],"application":{"name":"Choice","receiver":{"Array":[{"Param":"T"},1]},"types":[{"Param":"T"}],"indices":[]},"members":[member]})).unwrap());
                (
                    source_fact_scope::Declaration::ImplMember {
                        declaration: 0,
                        member: 0,
                    },
                    json!({"kind":"implMember","declaration":0,"member":0}),
                )
            }
        }
        _ => unreachable!(),
    };
    (p, target, code, wire, expected)
}

type ComparisonCase = (Program, source_fact_scope::Declaration, Code, Value, bool);

/// This adapter admits the WHOLE source-produced core program before checking
/// its ordinary main. The plain overlay adds no source fact policy and is not
/// evidence that the frontend's lexical map is preserved.
fn source_core_cases(root: &Path) -> Result<Vec<ComparisonCase>, String> {
    fn plain(stmt: &Stmt) -> Code {
        match stmt {
            Stmt::Block(stmts) => Code::Block(stmts.iter().map(plain).collect()),
            Stmt::Ite(test, yes, no) => {
                Code::Ite(test.clone(), Box::new(plain(yes)), Box::new(plain(no)))
            }
            Stmt::CaseE(value, arms) => Code::Case(
                value.clone(),
                arms.iter()
                    .map(|a| source_fact_scope::Case {
                        variant: a.variant.clone(),
                        binds: a.binds.clone(),
                        body: plain(&a.body),
                    })
                    .collect(),
            ),
            Stmt::CasePlace(m, p, arms) => Code::CasePlace(
                *m,
                p.clone(),
                arms.iter()
                    .map(|a| source_fact_scope::Case {
                        variant: a.variant.clone(),
                        binds: a.binds.clone(),
                        body: plain(&a.body),
                    })
                    .collect(),
            ),
            Stmt::Loop(label, body) => Code::Loop(label.clone(), Box::new(plain(body))),
            _ => Code::Leaf(stmt.clone()),
        }
    }
    let mut cases = vec![];
    for fixture in [
        "borrowed-enum-match.prvb",
        "generic-proof-join.prvb",
        "generic-proof-forks.prvb",
        "generic-kept-proofs.prvb",
        "generic-kept-joins.prvb",
        "generic-historical-proofs.prvb",
        "generic-kept-loops.prvb",
        "generic-while-conditions.prvb",
        "generic-proof-exports.prvb",
        "generic-compound-captures.prvb",
        "generic-conditional-proofs.prvb",
        "generic-compound-conditions.prvb",
        "generic-signed-models.prvb",
        "generic-struct-models.prvb",
        "generic-enum-models.prvb",
        "generic-enum-matches.prvb",
        "generic-enum-loops.prvb",
        "generic-enum-joins.prvb",
        "enum-arm-move.prvb",
        "generic-bare-model-contracts.prvb",
        "generic-logical-if.prvb",
        "generic-logical-match.prvb",
        "generic-logical-forall.prvb",
        "generic-overwrite.prvb",
        "generic-diverging-initializers.prvb",
        "generic-explicit-model.prvb",
        "generic-proposition-proofs.prvb",
        "generic-recursive-proposition.prvb",
        "logical-struct-models.prvb",
    ] {
        let source = std::fs::read_to_string(root.join("compiler/crates/elab/tests").join(fixture))
            .map_err(|e| e.to_string())?;
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        if resolved.errors() + checked.errors() != 0 {
            return Err(format!(
                "{fixture}: {}{}",
                resolved.render(),
                checked.render(&resolved)
            ));
        }
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
        if !elaborated.diags.is_empty() {
            return Err(format!("{fixture}: {}", elaborated.render(&resolved)));
        }
        if fixture == "borrowed-enum-match.prvb" {
            for name in ["observe", "replace"] {
                let (index, function) = elaborated
                    .program
                    .fns
                    .iter()
                    .enumerate()
                    .find(|(_, f)| f.name == name)
                    .ok_or_else(|| format!("{fixture}: missing {name}"))?;
                let code = plain(
                    function
                        .body
                        .as_ref()
                        .ok_or("missing borrowed match body")?,
                );
                let id = source_fact_scope::Declaration::Ordinary(index);
                let target = json!({"function":name});
                cases.push((
                    elaborated.program.clone(),
                    id,
                    scope(29, code.clone()),
                    target.clone(),
                    true,
                ));
                let Code::Block(mut statements) = code else {
                    return Err("missing source match block".into());
                };
                let Some(Code::CasePlace(mode, _, _)) = statements
                    .iter_mut()
                    .find(|s| matches!(s, Code::CasePlace(..)))
                else {
                    return Err("source fixture did not emit a borrowed case".into());
                };
                *mode = if *mode == proverb_core::CaseAccess::Borrow(Mode::Shr) {
                    proverb_core::CaseAccess::Borrow(Mode::Mut)
                } else {
                    proverb_core::CaseAccess::Borrow(Mode::Shr)
                };
                cases.push((
                    elaborated.program.clone(),
                    id,
                    Code::Block(statements),
                    target,
                    false,
                ));
            }
            continue;
        }
        let (index, main) = elaborated
            .program
            .fns
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == "main")
            .ok_or_else(|| format!("{fixture}: missing ordinary main"))?;
        let code = plain(
            main.body
                .as_ref()
                .ok_or("source comparison main has no body")?,
        );
        let id = source_fact_scope::Declaration::Ordinary(index);
        let mut forged = elaborated.program.clone();
        let certificate = forged
            .logical_definitions
            .iter_mut()
            .find(|d| d.name.starts_with("$source postcondition"))
            .ok_or("source comparison has no runtime proof certificate")?;
        certificate.value = proof_kernel::Term::Constant {
            name: "True.intro".into(),
            levels: vec![],
        };
        // This main calls a typed requirement. Whole Core admits its proof,
        // while the arithmetic-only overlay must defer to typed source control.
        let arithmetic_main = fixture != "generic-explicit-model.prvb";
        if !arithmetic_main {
            if main.typed_postcondition.is_none() {
                return Err(format!(
                    "{fixture}: main is missing its typed call certificate"
                ));
            }
            proverb_core::check_program(&elaborated.program)
                .map_err(|e| format!("{fixture}: valid Core rejected: {e}"))?;
            if proverb_core::check_program(&forged).is_ok() {
                return Err(format!("{fixture}: forged Core certificate accepted"));
            }
        }
        cases.push((
            elaborated.program,
            id,
            code.clone(),
            json!({"function":"main"}),
            arithmetic_main,
        ));
        cases.push((forged, id, code, json!({"function":"main"}), false));
    }
    Ok(cases)
}

pub fn compare(root: &Path, count: usize) -> bool {
    let result = (|| -> Result<(usize, usize), String> {
        let mut child = Adapter(
            Command::new(root.join("lean/.lake/build/bin/source-fact-scope"))
                .current_dir(root.join("lean"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()
                .map_err(|e| format!("build `cd lean && lake build source-fact-scope`: {e}"))?,
        );
        let mut input = child.0.stdin.take().unwrap();
        let mut output = BufReader::new(child.0.stdout.take().unwrap());
        let source_cases = source_core_cases(root)?;
        let total = count * 2 + source_cases.len();
        let mut accepted = 0;
        for seed in 0..total {
            let (program, identity, code, mut request, expected) = if seed < count {
                let (code, expected) = generated(seed);
                (
                    program(&code),
                    source_fact_scope::Declaration::Ordinary(1),
                    code,
                    json!({"function":"test"}),
                    expected,
                )
            } else if seed < count * 2 {
                let (p, id, code, target, expected) = generic_case(seed - count);
                (p, id, code, json!({"target":target}), expected)
            } else {
                source_cases[seed - count * 2].clone()
            };
            request["program"] = json!(program);
            request["code"] = wire(&code);
            writeln!(input, "{request}").map_err(|e| e.to_string())?;
            input.flush().map_err(|e| e.to_string())?;
            let mut line = String::new();
            output.read_line(&mut line).map_err(|e| e.to_string())?;
            let lean: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            let core = check_program_on(&program, 1).is_ok();
            let rust = source_fact_scope::check_program(
                &program,
                &[source_fact_scope::ScopedFunction {
                    diagnostic_name: "test".into(),
                    declaration: identity,
                    code: code.clone(),
                }],
            );
            if lean["ok"] != true
                || lean["core"] != core
                || lean["accepted"] != expected
                || rust.is_ok() != expected
            {
                let dir = root.join("compiler/target/source-fact-scope-failure");
                std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
                for (name, value) in [
                    ("request.json", request),
                    ("lean.json", lean.clone()),
                    ("rust.json", json!({"core":core,"result":rust})),
                ] {
                    std::fs::write(
                        dir.join(name),
                        serde_json::to_string_pretty(&value).unwrap(),
                    )
                    .map_err(|e| e.to_string())?;
                }
                return Err(format!(
                    "source fact scope {seed}: expected {expected}, Lean {lean}; request/results in {}",
                    dir.display()
                ));
            }
            accepted += usize::from(expected);
        }
        drop(input);
        if !child.0.wait().map_err(|e| e.to_string())?.success() {
            return Err("source-fact-scope adapter failed".into());
        }
        Ok((total, accepted))
    })();
    match result {
        Ok((total, accepted)) => {
            println!(
                "source fact scope: {total} requests, {accepted} accepted, 0 disagreements; ordinary/generic functions and trait/impl members, whole source-produced generic join programs and forged certificates, lexical scopes, joins and labeled transfers; frontend scope-map preservation remains a separate obligation"
            );
            true
        }
        Err(error) => {
            eprintln!("{error}");
            false
        }
    }
}
