use proverb_testkit::litmus::{accepted, name, rejected, report};
use serde_json::json;
use std::fs;
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[test]
fn rfc0202_trial_litmus() {
    let output = std::env::var_os("PROVERB_RFC0202_OUTPUT").expect("trial output file");
    let output = Mutex::new(BufWriter::new(fs::File::create(output).unwrap()));
    let paths = accepted().into_iter().chain(rejected()).collect::<Vec<_>>();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = paths.get(i) else { break };
                    let input = fs::read_to_string(path).unwrap();
                    let result = report(&input);
                    let errors = result.front_end.iter().chain(&result.elaboration).chain(&result.core)
                        .map(|e| json!({"code": e.code, "line": e.line, "message": e.message}))
                        .collect::<Vec<_>>();
                    let row = json!({"path": name(path), "errors": errors});
                    writeln!(output.lock().unwrap(), "{row}").unwrap();
                }
            });
        }
    });
    output.into_inner().unwrap().flush().unwrap();
}
