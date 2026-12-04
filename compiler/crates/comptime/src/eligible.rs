//! Which functions macro code may call (`macro.fn.code`), decided on the
//! checked core before anything runs: no `trusted` or foreign function, no
//! permission taken or given, no mutable static read. A call through a
//! function pointer is decided when it runs: the evaluator refuses a
//! trusted function.

use proverb_core::{Arg, CallTarget, Linkage, Operand, Place, Program, RVal, Root, Stmt};
use std::collections::{HashMap, VecDeque};

/// Why `function` may not be run, with the chain of calls from it to the
/// function that is the reason, or `None` when it may.
pub fn check(program: &Program, function: &str) -> Option<(Vec<String>, String)> {
    let fns: HashMap<&str, &proverb_core::FnDecl> = program
        .fns
        .iter()
        .map(|f| (f.name.as_str(), f))
        .chain(
            program
                .generics
                .functions
                .iter()
                .map(|g| (g.definition.name.as_str(), &g.definition)),
        )
        .collect();
    let mut from: HashMap<String, String> = HashMap::new();
    let mut queue = VecDeque::from([function.to_string()]);
    from.insert(function.to_string(), String::new());
    while let Some(f) = queue.pop_front() {
        let chain = || {
            let mut c = vec![f.clone()];
            let mut at = f.clone();
            while let Some(p) = from.get(&at).filter(|p| !p.is_empty()) {
                c.push(p.clone());
                at = p.clone();
            }
            c.reverse();
            c
        };
        let Some(d) = fns.get(f.as_str()) else {
            continue;
        };
        if d.linkage == Linkage::C {
            return Some((chain(), format!("`{f}` is a foreign function")));
        }
        if !d.needs.is_empty() || !d.gives.is_empty() {
            return Some((chain(), format!("`{f}` takes or gives a permission")));
        }
        let Some(body) = &d.body else {
            if scope_or_accessor(&f) {
                continue;
            }
            return Some((chain(), format!("`{f}` is trusted")));
        };
        let mut calls = Vec::new();
        let mut statics = Vec::new();
        visit(body, &mut calls, &mut statics);
        if let Some(x) = statics
            .iter()
            .find(|x| program.statics.iter().any(|s| s.name == **x && s.is_mut))
        {
            return Some((chain(), format!("`{f}` reads the mutable static `{x}`")));
        }
        for c in calls {
            if !from.contains_key(&c) {
                from.insert(c.clone(), f.clone());
                queue.push_back(c);
            }
        }
    }
    None
}

/// The lending scopes and the lifetime library's accessors, by which
/// ordinary code holds `&` and `&mut`: macro code may use them.
fn scope_or_accessor(f: &str) -> bool {
    [
        "Lending.",
        "LendingMut.",
        "lend",
        "Ref.deref",
        "RefMut.deref",
    ]
    .iter()
    .any(|p| f.starts_with(p))
}

fn visit(s: &Stmt, calls: &mut Vec<String>, statics: &mut Vec<String>) {
    let place = |p: &Place, statics: &mut Vec<String>| match p {
        Place::Stat(x) | Place::Elem(Root::Stat(x), _) | Place::Range(Root::Stat(x), _, _) => {
            statics.push(x.clone())
        }
        _ => {}
    };
    let operand = |o: &Operand, statics: &mut Vec<String>, calls: &mut Vec<String>| match o {
        Operand::Copy(p) | Operand::Move(p) => match p {
            Place::Stat(x) | Place::Elem(Root::Stat(x), _) | Place::Range(Root::Stat(x), _, _) => {
                statics.push(x.clone())
            }
            _ => {}
        },
        Operand::FnAddr(f) => calls.push(f.clone()),
        Operand::FnInstance(CallTarget::Function(f, ..)) => calls.push(f.clone()),
        _ => {}
    };
    let args = |a: &[Arg], statics: &mut Vec<String>, calls: &mut Vec<String>| {
        for a in a {
            match a {
                Arg::Val(o) => operand(o, statics, calls),
                Arg::Shr(p) | Arg::Mut(p) => {
                    if let Place::Stat(x) = p {
                        statics.push(x.clone())
                    }
                }
            }
        }
    };
    match s {
        Stmt::Block(ss) => ss.iter().for_each(|s| visit(s, calls, statics)),
        Stmt::Ite(o, a, b) => {
            operand(o, statics, calls);
            visit(a, calls, statics);
            visit(b, calls, statics);
        }
        Stmt::CaseE(o, arms) => {
            operand(o, statics, calls);
            arms.iter().for_each(|a| visit(&a.body, calls, statics));
        }
        Stmt::Loop(_, b) => visit(b, calls, statics),
        Stmt::Ret(o, _) | Stmt::Assert(o) | Stmt::Store(_, o, _) => operand(o, statics, calls),
        Stmt::Hold(_, _, p) => place(p, statics),
        Stmt::HoldCall(_, f, a, _, _) => {
            calls.push(f.clone());
            args(a, statics, calls);
        }
        Stmt::Enter(_, f, _, _) => calls.push(f.clone()),
        Stmt::Assign(_, r) => match r {
            RVal::Use(o) | RVal::Unary(_, o) | RVal::ArrayRepeat(o, _) => {
                operand(o, statics, calls)
            }
            RVal::Prim(_, a, b) => {
                operand(a, statics, calls);
                operand(b, statics, calls);
            }
            RVal::Call(f, a, _, _) => {
                calls.push(f.clone());
                args(a, statics, calls);
            }
            RVal::Instance(t, a, _, _) => {
                if let CallTarget::Function(f, ..) = t {
                    calls.push(f.clone());
                }
                args(a, statics, calls);
            }
            RVal::CallPtr(o, a) => {
                operand(o, statics, calls);
                args(a, statics, calls);
            }
            RVal::Construct(_, fs) | RVal::Struct(_, fs) => {
                fs.iter().for_each(|(_, o)| operand(o, statics, calls))
            }
            RVal::Variant(_, _, os) | RVal::Enum(_, _, os) | RVal::Array(os) => {
                os.iter().for_each(|o| operand(o, statics, calls))
            }
            RVal::Len(p) => place(p, statics),
            RVal::EmptyArray(_) | RVal::Deref(..) => {}
        },
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::check;
    use proverb_core::Program;

    fn f(name: &str, body: &str, extra: &str) -> String {
        format!(
            r#"{{"name": "{name}", "params": [], "lparams": [], "needs": [], "needs_p": [],
                "ret": "Unit", "gives": [], "gives_p": [], "body": {body} {extra}}}"#
        )
    }

    fn program(fns: &[String], statics: &str) -> Program {
        serde_json::from_str(&format!(
            r#"{{"structs": [], "enums": [], "perms": [], "fns": [{}], "statics": [{statics}]}}"#,
            fns.join(",")
        ))
        .unwrap()
    }

    fn call(g: &str) -> String {
        format!(
            r#"{{"Block": [{{"Var": ["x", "Unit"]}}, {{"Assign": [{{"Loc": "x"}}, {{"Call": ["{g}", [], [], []]}}]}}, {{"Ret": ["Unit", []]}}]}}"#
        )
    }

    #[test]
    fn a_chain_to_a_trusted_function_is_named() {
        let p = program(
            &[
                f("m", &call("helper"), ""),
                f("helper", &call("alloc"), ""),
                f("alloc", "null", ""),
                f("pure", r#"{"Ret": ["Unit", []]}"#, ""),
            ],
            "",
        );
        let (chain, why) = check(&p, "m").unwrap();
        assert_eq!(chain, ["m", "helper", "alloc"]);
        assert!(why.contains("trusted"));
        assert!(check(&p, "pure").is_none());
    }

    #[test]
    fn foreign_functions_permissions_and_mutable_statics_are_refused() {
        let read = r#"{"Block": [{"Var": ["x", {"Int": 32}]}, {"Assign": [{"Loc": "x"}, {"Use": {"Copy": {"Stat": "S"}}}]}, {"Ret": ["Unit", []]}]}"#;
        let p = program(
            &[
                f("c", r#"{"Ret": ["Unit", []]}"#, r#", "linkage": "C""#),
                f("r", read, ""),
            ],
            r#"{"name": "S", "ty": {"Int": 32}, "init": {"Nat": 1}, "mut": true}"#,
        );
        assert!(check(&p, "c").unwrap().1.contains("foreign"));
        assert!(check(&p, "r").unwrap().1.contains("mutable static `S`"));
    }
}
