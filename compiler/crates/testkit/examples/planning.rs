//! Measure erasure of the same checked roots at each planning level.
//! Elaboration, checking, declaration indexing and JSON I/O are outside
//! the timer. For the runtime experiment see perf/runtime/streams/planning.py.
use proverb_erase::chapter13::{Erasure, Planning, Specialization};
use proverb_target::Target;
use std::{fs, path::Path, time::Instant};

fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(measure)
        .unwrap()
        .join()
        .unwrap()
}
fn measure() {
    let target = Target::host();
    let policies = [
        Planning::Reference,
        Planning::Facts,
        Planning::Guards,
        Planning::Semantic,
        Planning::Compact,
        Planning::Full,
    ];
    println!("case,round,policy,erase_ns,statements,orders");
    for arg in std::env::args().skip(1) {
        let file = Path::new(&arg);
        let name = file.file_stem().unwrap().to_str().unwrap();
        let source = fs::read_to_string(file).unwrap();
        proverb_testkit::checked::with_program(&source, target, |checked, main| {
            let prefix = main.strip_suffix("main").unwrap();
            let plans = policies.map(|policy| {
                Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
                    .unwrap()
                    .with_planning(policy)
            });
            let root = ["process", "distance"]
                .map(|n| format!("{prefix}{n}"))
                .into_iter()
                .find(|n| plans[0].root(n).is_some())
                .unwrap();
            for round in 0..=25 {
                for i in 0..plans.len() {
                    let index = (i + round) % plans.len();
                    let policy = policies[index];
                    let start = Instant::now();
                    let program = plans[index].collect_roots(&[root.as_str()], 1).unwrap();
                    let ns = start.elapsed().as_nanos();
                    if round == 0 {
                        let dest = file.with_extension(format!("{policy:?}.json"));
                        fs::write(dest, serde_json::to_vec(&program).unwrap()).unwrap();
                    } else {
                        let statements = program.functions.iter().flat_map(|f| f.statements.iter());
                        let orders = statements
                            .clone()
                            .filter(|s| matches!(s, proverb_erase::Stmt::Order { .. }))
                            .count();
                        println!(
                            "{name},{round},{policy:?},{ns},{},{orders}",
                            statements.count()
                        );
                    }
                }
            }
        })
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    }
}
