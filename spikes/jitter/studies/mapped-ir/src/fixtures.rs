use anyhow::{Result, ensure};
use proverb_erase::{Checked, Program, erase};
use proverb_resolve::{PackageSource, parse_all, resolve_parsed, with_std};

pub fn source(name: &str) -> String {
    match name {
        "flat" => (0..1000).map(|i| format!("pub fn leaf{i}() -> u32 {{ {}u32 }}\n", i + 1)).collect(),
        "normalmix" => (0..1000).map(|i| format!("pub fn mix{i}(x: u32, y: u32) -> u32 {{ let a = x ^ {i}u32; if a > y {{ a & y }} else {{ a | y }} }}\n")).collect(),
        "full750" => {
            let bodies = [
                include_str!("../../../../../perf/runtime/ackermann/idiomatic.prvb"),
                include_str!("../../../../../perf/runtime/collatz/idiomatic.prvb"),
                include_str!("../../../../../perf/runtime/fibonacci/idiomatic.prvb"),
                include_str!("../../../../../perf/runtime/ackermann/optimized.prvb"),
                include_str!("../../../../../perf/runtime/collatz/optimized.prvb"),
                include_str!("../../../../../perf/runtime/fibonacci/optimized.prvb"),
            ];
            let mut out = String::new();
            for i in 0..750 {
                let mut body = bodies[i % 6].replace("pub extern fn", "pub fn");
                for word in ["bench", "ack", "fib"] {
                    body = body.replace(&format!("{word}("), &format!("{word}{i}("));
                }
                out.push_str(&body);
            }
            out
        }
        _ => unreachable!()
    }
}

pub fn compile(text: String) -> Result<Program> {
    let sources = with_std(vec![PackageSource {
        name: "bench".into(),
        standard: false,
        shown_under: "bench".into(),
        files: vec![("lib.prvb".into(), text)],
    }]);
    let parsed = parse_all(&sources, 1);
    let r = resolve_parsed(sources, parsed, 1);
    ensure!(r.errors() == 0, "{}", r.render());
    let t = proverb_types::check_with_locals(&r, 1);
    ensure!(t.errors() == 0, "{}", t.render(&r));
    let e = proverb_elab::elaborate(&r, &t, 1);
    ensure!(e.diags.is_empty(), "{}", e.render(&r));
    ensure!(
        proverb_elab::check_core(&r, &e).is_none(),
        "source check failed"
    );
    Ok(erase(&Checked::new(&e.program)?, 1)?)
}
