use std::fs;
use std::path::Path;

/// Compare the Lean run with three erased interpreters and each distinct
/// policy output on all six backend/profile combinations.
pub fn compare_core(root: &Path, corpus: Option<&Path>) -> bool {
    use crate::chapter13_corpus::Model;
    let corpus = corpus.map_or_else(|| root.join("litmus-chapter13"), Path::to_path_buf);
    match Model::Run
        .output(root, &corpus)
        .and_then(|bytes| compare_runs(&corpus, &bytes))
    {
        Ok(ok) => ok,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// Compare, as `compare_core` does, `count` random programs from seeds
/// `seed..seed + count`, written by the Lean generator
/// (`CoreSpec.Kernel.Fuzz`), and checks their mutants: the model's checker
/// must accept each program and reject each mutant under the rule its
/// planted mistake breaks, and the compiler's checker must give each mutant
/// the model's error.
pub fn fuzz(root: &Path, seed: u64, count: u64) -> bool {
    let binary = root.join("lean/.lake/build/bin/export");
    if !binary.is_file() {
        eprintln!("error: this comparison requires `cd lean && lake build export`");
        return false;
    }
    let dir = root.join("compiler/target/fuzz-chapter13");
    if let Err(e) = fs::remove_dir_all(&dir)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        eprintln!("error: {}: {e}", dir.display());
        return false;
    }
    let status = std::process::Command::new(binary)
        // Run beside lean-toolchain so elan can resolve the pinned Lean without a default.
        .current_dir(root.join("lean"))
        .args(["fuzz", &seed.to_string(), &count.to_string()])
        .arg(&dir)
        .status();
    let verdicts = match status {
        Ok(s) => s.success(),
        Err(e) => {
            eprintln!("error: export: {e}");
            return false;
        }
    };
    if !verdicts {
        eprintln!(
            "error: the model's checker gave a generated program a verdict it was not meant to have"
        );
    }
    let rejects = match crate::chapter13_corpus::check_rejects(&dir) {
        Ok((count, disagreements)) => {
            for d in &disagreements {
                eprintln!("{d}");
            }
            println!(
                "planted mistakes: {count} programs checked by the compiler, {} disagreements with the model",
                disagreements.len()
            );
            disagreements.is_empty()
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    };
    let runs = compare_core(root, Some(&dir));
    verdicts && rejects && runs
}

pub(crate) fn compare_runs(corpus: &Path, bytes: &[u8]) -> Result<bool, String> {
    compare_runtime(corpus, bytes, true)
}

// A source-to-core comparison can provide the runtime outcomes alone.
// CoreRunMain always supplies the tree observations and charges as well.
pub(crate) fn compare_runtime(
    corpus: &Path,
    bytes: &[u8],
    require_tree: bool,
) -> Result<bool, String> {
    use crate::chapter13_corpus::Model;
    use proverb_erase::chapter13 as ch13;
    let (mut ran, mut skipped, mut bad, mut through_shared) = (0, 0, 0, 0);
    let (mut blocked, mut refused, mut attempts, mut elsewhere) = (0, 0, 0, 0);
    let (mut tree_runs, mut tree_refusals) = (0, 0);
    let mut admitted = 0;
    let probe = aggregate_probe()?;
    Model::Run.visit(corpus, bytes, None, |path, name, v, checked| {
        let want = v["outcome"]
            .as_str()
            .ok_or_else(|| format!("core-run: missing outcome for {name}"))?;
        let expected = path.with_extension("expect");
        match fs::read_to_string(&expected) {
            Ok(must) if must.trim() != want => {
                eprintln!(
                    "{name}: Lean {want}, but its run line wants {}",
                    must.trim()
                );
                bad += 1;
            }
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("{}: {e}", expected.display()));
            }
            _ => {}
        }
        if want.starts_with("stuck: ") || want == "out of fuel" {
            println!("skipped {name}: the model {want}");
            skipped += 1;
            return Ok(());
        }
        if v["treeProbe"] != probe {
            return Err(format!(
                "aggregate result: Lean {}, evaluator {probe}",
                v["treeProbe"]
            ));
        }
        // Compare each policy, even when the resulting programs agree.
        // A matching refusal still fails this runtime gate, unless a rule
        // says that the program is not built, but no backend was attempted.
        // Report the missing policy once at erasure.
        let mut policies: Vec<(&str, proverb_erase::Program)> = vec![];
        let keys = ["erased", "erasedShared", "erasedThreshold"];
        for ((policy, _, _, what), key) in
            crate::lean_erase::compared_policies().into_iter().zip(keys)
        {
            let erased = v[key]
                .as_str()
                .ok_or_else(|| format!("core-run: missing {key} outcome for {name}"))?;
            let result = ch13::erase_with(checked, checked.target(), policy, 1);
            let ir = match result {
                Ok(ir) => ir,
                Err(e) if e.refusal().is_some() && erased == format!("not erased: {e}") => {
                    refused += 1;
                    continue;
                }
                Err(e) => {
                    blocked += 1;
                    if erased == format!("not erased: {e}") {
                        eprintln!("{name}{what}: Lean {want}, both erasers refused: {e}");
                    } else {
                        bad += 1;
                        eprintln!(
                            "{name}{what}: Lean {want}, Lean IR {erased}, compiler erasure: {e}"
                        );
                    }
                    continue;
                }
            };
            if erased != want {
                eprintln!("{name}{what}: Lean {want}, Lean IR {erased}");
                bad += 1;
            }
            if policy == ch13::Specialization::AlwaysSpecialize
                && (require_tree || v.get("tree").is_some())
            {
                match compare_tree(name, &ir, want, v) {
                    Ok(TreeRun::Prepared) => {
                        tree_runs += 1;
                        admitted += 1;
                    }
                    Ok(TreeRun::DirectOnly) => tree_runs += 1,
                    Ok(TreeRun::Refused) => tree_refusals += 1,
                    Err(why) => {
                        eprintln!("{why}");
                        bad += 1;
                    }
                }
            }
            if policies.iter().any(|(_, p)| *p == ir) {
                continue;
            }
            if policy == ch13::Specialization::AlwaysShare {
                through_shared += 1;
            }
            policies.push((what, ir));
        }
        // The model runs any target's program, this machine only its own.
        if checked.target() != proverb_target::Target::LITTLE_64 {
            elsewhere += 1;
            return Ok(());
        }
        if !policies.is_empty() {
            ran += 1;
        }
        type Run = fn(&proverb_erase::Program) -> Result<String, String>;
        let backends: [(&str, Run); 6] = [
            ("C (sanitized)", |ir| {
                proverb_testkit::run_ir_c(ir, false, true)
            }),
            ("C (sanitized, optimized)", |ir| {
                proverb_testkit::run_ir_c(ir, true, true)
            }),
            ("Cranelift", |ir| {
                proverb_testkit::run_ir_native(ir, false, false)
            }),
            ("Cranelift (optimized)", |ir| {
                proverb_testkit::run_ir_native(ir, true, false)
            }),
            ("LLVM O0", |ir| {
                proverb_testkit::run_ir_native(ir, false, true)
            }),
            ("LLVM O3", |ir| {
                proverb_testkit::run_ir_native(ir, true, true)
            }),
        ];
        for (policy, ir) in &policies {
            for (label, run) in backends {
                attempts += 1;
                let got = run(ir);
                if got.as_deref() != Ok(want) {
                    eprintln!("{name}: Lean {want}, {label}{policy} {got:?}");
                    bad += 1;
                }
            }
        }
        Ok(())
    })?;
    println!(
        "chapter 13 runtime: {ran} programs compared with the Lean run ({through_shared} also through shared generic bodies), {attempts} backend runs, {tree_runs} tree comparisons ({admitted} also prepared), {tree_refusals} matching refusals, {elsewhere} for another target compared only with the model's erasure, {skipped} skipped, {refused} policies refused by a rule, {blocked} blocked at erasure, {bad} disagreements"
    );
    Ok(bad == 0 && blocked == 0 && ran > 0)
}

/// Match TreeRun.whole without flattening aggregate nodes or resolving
/// symbolic addresses to machine addresses.
fn whole(ir: &proverb_erase::Program, v: &proverb_eval::Val) -> String {
    use proverb_eval::{Step, Val};
    let fields = |vs: &[Val]| {
        vs.iter()
            .map(|x| whole(ir, x))
            .collect::<Vec<_>>()
            .join(",")
    };
    match v {
        Val::Empty => "_".into(),
        Val::Unit => "unit".into(),
        Val::Int(n) => n.to_string(),
        Val::Bool(b) => b.to_string(),
        Val::Char(c) => format!("c{c}"),
        Val::Fn(g) => {
            let name = &ir.functions[*g].name;
            format!("fn{}:{name}", name.chars().count())
        }
        Val::Ref(r) | Val::Slice(r, ..) => {
            use std::fmt::Write;
            let mut text = format!("&{}", r.cell);
            for step in &r.path {
                match step {
                    Step::Field { index, of } => write!(text, ".{index}/{of}"),
                    Step::Element(i) => write!(text, "[{i}]"),
                    Step::Payload { variant, field } => write!(text, "@{variant}.{field}"),
                }
                .unwrap();
            }
            if let Val::Slice(_, lo, n) = v {
                write!(text, ":{lo}+{n}").unwrap();
            }
            text
        }
        Val::Struct(vs) => format!("({})", fields(vs)),
        Val::Enum(tag, vs) => format!("#{tag}({})", fields(vs)),
        Val::Array(vs) => format!("[{}]", fields(vs)),
        // only a macro's own run makes these, and it has no output here
        Val::Name(_) | Val::Made { .. } | Val::Pack { .. } | Val::Diagnostic { .. } => {
            "code".into()
        }
    }
}

/// A separate entry because the native harness observes only scalar mains.
/// Keep the layout and statements in sync with TreeRun.aggregate.
fn aggregate_probe() -> Result<String, String> {
    use proverb_erase::{
        Enum, Field, Function, Index, Local, LocalId, Operand, Place, Program, Static, Stmt,
        StmtId, Struct, Type, TypeId, Value, Variant,
    };
    use proverb_eval::{Budget, NoHost, Prepared};
    let place = |i| Place::local(LocalId(i));
    let read = |i| Operand::Read(place(i));
    let a = Place::static_(0);
    let statements = vec![
        Stmt::Assign(place(0), Value::Enum(0, 0, vec![Operand::Read(a.clone())])),
        Stmt::Assign(
            place(1),
            Value::Address(a.clone().element(Index::Literal(1))),
        ),
        Stmt::Assign(
            place(2),
            Value::Range(a, Index::Literal(1), Index::Literal(2)),
        ),
        Stmt::Assign(
            place(4),
            Value::Struct(
                0,
                vec![
                    read(0),
                    read(1),
                    read(2),
                    Operand::Unit,
                    read(3),
                    Operand::Char(97),
                ],
            ),
        ),
        Stmt::Return(read(4)),
        Stmt::Block((0..5).map(StmtId).collect()),
    ];
    let ir = Program {
        types: vec![
            Type::U32,
            Type::Array(TypeId(0), 2),
            Type::Enum(0),
            Type::Pointer(TypeId(0)),
            Type::Slice(TypeId(0)),
            Type::Unit,
            Type::Char,
            Type::Struct(0),
        ],
        statics: vec![Static {
            name: "a".into(),
            ty: TypeId(1),
            init: vec![Operand::U32(23), Operand::U32(42)],
            variants: vec![],
        }]
        .into(),
        enums: vec![Enum {
            name: "E".into(),
            linkage: Default::default(),
            untagged: false,
            tag: None,
            tag_values: vec![],
            variants: vec![Variant {
                name: "A".into(),
                fields: vec![TypeId(1)],
            }],
        }],
        structs: vec![Struct {
            name: "S".into(),
            linkage: Default::default(),
            copy: false,
            discard: true,
            has_erased_fields: false,
            foreign: false,
            align: None,
            shared_writes: false,
            fields: [2, 3, 4, 5, 0, 6]
                .into_iter()
                .enumerate()
                .map(|(i, t)| Field {
                    name: i.to_string(),
                    ty: TypeId(t),
                })
                .collect(),
        }],
        functions: vec![Function {
            name: "main".into(),
            linkage: Default::default(),
            params: vec![],
            result: TypeId(7),
            body: Some(StmtId(5)),
            statements,
            locals: [2, 3, 4, 0, 7]
                .into_iter()
                .enumerate()
                .map(|(i, t)| Local {
                    name: i.to_string(),
                    ty: TypeId(t),
                })
                .collect(),
        }]
        .into(),
        ..Program::default()
    };
    Prepared::new(&ir, 0, |_| false)
        .and_then(|p| p.evaluate(vec![], Budget::default(), &mut NoHost).0)
        .map(|v| whole(&ir, &v))
        .map_err(|e| format!("aggregate probe: {e:?}"))
}

#[derive(Debug, PartialEq, Eq)]
enum TreeRun {
    Prepared,
    DirectOnly,
    Refused,
}

/// Cross-check specialized, erased programs even on a different target.
/// Allocation, raw memory operations, atomic steps and foreign functions have
/// no compile-time interpretation.
/// A refusal is counted separately, and both interpreters must name the same
/// operation. Every normal runtime comparison still applies to those programs.
fn compare_tree(
    name: &str,
    ir: &proverb_erase::Program,
    want: &str,
    row: &serde_json::Value,
) -> Result<TreeRun, String> {
    let lean = row["tree"]
        .as_str()
        .ok_or_else(|| format!("core-run: missing tree for {name}"))?;
    use proverb_eval::{Budget, NoHost, Prepared};
    let entry = ir
        .functions
        .iter()
        .position(|f| f.name == "main")
        .ok_or("missing main")?;
    let budget = Budget::default();
    let (raw, used) = proverb_eval::run(ir, entry, budget);
    let got = proverb_eval::render(ir, entry, &raw);
    let result = raw.as_ref().ok().map(|v| whole(ir, v));
    if row.get("treeResult") != Some(&serde_json::json!(result)) {
        return Err(format!(
            "{name}: Lean tree {}, evaluator {result:?}",
            row["treeResult"]
        ));
    }
    let prepared = Prepared::new(ir, entry, |_| false);
    if got != lean {
        return Err(format!(
            "{name}: Lean on trees {lean}, compiler evaluator {got}"
        ));
    }
    let refused = matches!(
        lean,
        "stuck: pointerCast"
            | "stuck: pointerAddress"
            | "stuck: pointerTag"
            | "stuck: pointerClear"
            | "stuck: copyBytes"
            | "stuck: emptyPtr"
            | "stuck: tryAlloc"
            | "stuck: isNull"
            | "stuck: nullPtr"
            | "stuck: moveBytes"
            | "stuck: setBytes"
            | "stuck: free"
            | "stuck: foreign function"
            | "stuck: atomic"
    ) || (lean == "stuck: a call of aligned_alloc, which has no body"
        && ir
            .functions
            .iter()
            .any(|f| f.name == "aligned_alloc" && f.body.is_none()));
    let mut admitted = prepared.is_ok();
    match prepared {
        Ok(p) => {
            let (actual, cost) = p.evaluate(vec![], budget, &mut NoHost);
            let rendered = proverb_eval::render(ir, entry, &actual);
            if row["treePrepared"] != rendered {
                return Err(format!(
                    "{name}: Lean prepared {}, evaluator {rendered}",
                    row["treePrepared"]
                ));
            }
            if rendered == "stuck: call outside the admitted code" {
                admitted = false;
            } else if refused || actual != raw || cost != used {
                return Err(format!(
                    "{name}: admitted entry gave {actual:?} at {cost:?}, direct run {raw:?} at {used:?}"
                ));
            }
        }
        // Admission visits even untaken branches of direct callees.
        Err(proverb_eval::Stop::Stuck(reason))
            if refused
                || reason.starts_with("unsupported compile-time operation ")
                || reason.starts_with("no supplied implementation of ")
                || reason.starts_with("foreign function")
                || reason == "a writable static" => {}
        Err(e) => return Err(format!("{name}: unexpected admission failure {e:?}")),
    }
    if !refused && got != want {
        return Err(format!("{name}: Lean {want}, both tree evaluators {got}"));
    }
    // TreeRun retains high-water marks only for completed returns.
    let usage = serde_json::json!([used.steps, used.bytes, used.depth]);
    if got.starts_with("returns") && row["treeUsed"] != usage {
        return Err(format!(
            "{name}: Lean counts {} (steps, bytes, nested calls), compiler counts {usage}",
            row["treeUsed"]
        ));
    }
    let budgets = proverb_eval::tight();
    let tight = row["treeTight"]
        .as_array()
        .filter(|xs| xs.len() == budgets.len())
        .ok_or_else(|| format!("core-run: missing or malformed treeTight for {name}"))?;
    for (budget, lean) in budgets.into_iter().zip(tight) {
        let got = proverb_eval::run_main(ir, budget);
        if *lean != got {
            return Err(format!(
                "{name}: under {budget:?}, Lean on trees {lean}, compiler evaluator {got}"
            ));
        }
    }
    Ok(if refused {
        TreeRun::Refused
    } else if admitted {
        TreeRun::Prepared
    } else {
        TreeRun::DirectOnly
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13_corpus::Model;
    use serde_json::json;

    #[test]
    fn reject_wrong_tree_costs_and_unaccounted_refusals() {
        use proverb_erase::{Function, Operand, Program, Stmt, StmtId, Type, TypeId};
        let ir = Program {
            types: vec![Type::U32],
            functions: vec![Function {
                name: "main".into(),
                linkage: Default::default(),
                params: vec![],
                locals: vec![],
                result: TypeId(0),
                body: Some(StmtId(0)),
                statements: vec![Stmt::Return(Operand::U32(7))],
            }]
            .into(),
            ..Program::default()
        };
        let want = "returns 7";
        let row = json!({"tree": want, "treeResult":"7", "treePrepared":want,"treeUsed": [1, 0, 1], "treeTight": [want, want, want]});
        assert_eq!(
            compare_tree("seven", &ir, want, &row),
            Ok(TreeRun::Prepared)
        );
        for (key, wrong) in [
            ("treeResult", json!("(7)")),
            ("treePrepared", json!("aborts")),
            ("treeUsed", json!([1, 8, 1])),
            ("treeTight", json!([want, "aborts", want])),
            ("treeTight", json!([want, want])),
            ("tree", json!("stuck: free")),
        ] {
            let mut bad = row.clone();
            bad[key] = wrong;
            assert!(compare_tree("seven", &ir, want, &bad).is_err());
        }
    }

    #[test]
    fn account_for_every_runnable_main_even_when_the_model_is_stuck() {
        let corpus = crate::repo::root().join("litmus-chapter13");
        let dir = std::env::temp_dir().join(format!("runtime-rows-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::copy(corpus.join("prelude.json"), dir.join("prelude.json")).unwrap();
        let file = "primitive-runs-a-complement-of-a-boolean.accept.json";
        fs::copy(corpus.join(file), dir.join(file)).unwrap();
        let library = dir.join("library.accept.json");
        let empty = proverb_core::chapter13::Program::default();
        fs::write(
            &library,
            json!({"name":"library","accept":true,"program":empty}).to_string(),
        )
        .unwrap();
        let name = "primitive runs, a complement of a boolean";
        let answer = json!({"name":name, "outcome":"out of fuel"}).to_string();
        let visit = |bytes| {
            Model::Run.visit(&dir, bytes, None, |_, n, _, _| {
                assert_eq!(n, name);
                Ok(())
            })
        };
        assert_eq!(visit(answer.as_bytes()), Ok(1));
        assert!(visit(b"").unwrap_err().contains(name));
        assert!(
            compare_runs(&dir, json!({"name":name}).to_string().as_bytes())
                .unwrap_err()
                .contains("outcome")
        );
        assert_eq!(compare_runs(&dir, answer.as_bytes()), Ok(false));
        fs::write(library.with_extension("expect"), "returns true").unwrap();
        assert!(
            visit(answer.as_bytes())
                .unwrap_err()
                .contains("runnable main")
        );
        fs::remove_dir_all(dir).unwrap();
    }
}
