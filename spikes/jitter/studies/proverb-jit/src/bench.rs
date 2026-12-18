// Fresh sessions in one process. No disk access in timed regions.
use super::*;

pub fn run() -> Result<(), String> {
    let a = include_str!("../samples/v1.prvb");
    let b = include_str!("../samples/v2.prvb");
    println!("Four functions, three executed");
    measure(a, b, 41, 61, 3)?;
    let mut chain = String::from("fn main() -> u32 { f1(0) }\n");
    for i in 1..99 {
        chain.push_str(&format!("fn f{i}(x: u32) -> u32 {{ f{}(x + 1) }}\n", i + 1));
    }
    chain.push_str("fn f99(x: u32) -> u32 { x + 1 }\n");
    let edited = chain.replace("{ x + 1 }", "{ x + 2 }");
    println!("100 functions, all executed");
    measure(&chain, &edited, 99, 100, 100)
}

fn measure(a: &str, b: &str, v1: u32, v2: u32, count: usize) -> Result<(), String> {
    let mut groups: [Vec<[Duration; 6]>; 4] = Default::default();
    let mut phases = vec![];
    for n in 0..34 {
        let mut session = Session::default();
        for (i, (src, expected, bodies)) in [(a, v1, count), (a, v1, 0), (b, v2, 1), (a, v1, 0)]
            .into_iter()
            .enumerate()
        {
            let start = Instant::now();
            let r = session.run(src, &[])?;
            let total = start.elapsed();
            assert_eq!(r.value, expected);
            assert_eq!(r.stats.compiled.len(), bodies);
            if n == 3 && i == 2 {
                println!(
                    "Edit compiled {:?}. Runtime core (reused, checked) {:?}",
                    r.stats.compiled,
                    r.proof_counts.unwrap()
                );
            }
            if n >= 3 {
                if i == 2 {
                    phases.push(session.images[src].phases);
                }
                groups[i].push([
                    r.frontend,
                    r.setup,
                    r.execution,
                    total,
                    r.stats.lowering,
                    r.stats.codegen,
                ]);
            }
        }
    }
    println!(
        "31 sessions after 3 warmups. Times in us. 'run' includes lowering, stubs, codegen, slot lookup and execution."
    );
    println!("case        front     setup       run     total   p95 tot     lower    native");
    for (name, group) in ["cold", "repeat", "edit", "revert"].into_iter().zip(groups) {
        print!("{name:<8}");
        for (phase, index) in [
            (0, 15),
            (1, 15),
            (2, 15),
            (3, 15),
            (3, 29),
            (4, 15),
            (5, 15),
        ] {
            let mut values = group.iter().map(|g| g[phase]).collect::<Vec<_>>();
            values.sort_unstable();
            print!(" {:9.3}", values[index].as_secs_f64() * 1e6);
        }
        println!();
    }
    print!("Edit frontend medians (us)");
    for (i, name) in [
        "parse+resolve",
        "types",
        "elab",
        "checks",
        "erase+prepare+keys",
    ]
    .iter()
    .enumerate()
    {
        phases.sort_unstable_by_key(|g| g[i]);
        print!(" {name}={:.2}", phases[15][i].as_secs_f64() * 1e6);
    }
    println!();
    Ok(())
}
