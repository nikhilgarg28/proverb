//! Compare explicit proof terms with Lean's actual kernel, including every
//! Rust-accepted term. No core-search verdict substitutes for a certificate.
use proverb_core::proof_kernel::{Term, check, corpus};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::{Command, Stdio};

pub fn compare(root: &Path, generated: usize) -> bool {
    let executable = root.join("lean/.lake/build/bin/proof-kernel");
    if !executable.is_file() {
        eprintln!(
            "error: build the Lean kernel reference first: cd lean && lake build proof-kernel"
        );
        return false;
    }
    let dir = root.join("compiler/target/proof-kernel");
    if let Err(e) = fs::create_dir_all(&dir) {
        eprintln!("error: {e}");
        return false;
    }
    let cases = corpus::requests(generated)
        .into_iter()
        .map(|(n, r, e)| (n, r, Some(e)))
        .chain(
            corpus::arbitrary(generated)
                .into_iter()
                .chain(corpus::arbitrary_propositions(generated))
                .chain(corpus::arbitrary_groups(generated))
                .chain(corpus::damaged_certificates(generated))
                .map(|(n, r)| (n, r, None)),
        )
        .collect::<Vec<_>>();
    let output = dir.join("lean.jsonl");
    let run = || -> io::Result<String> {
        let mut child = Command::new(&executable)
            .current_dir(root.join("lean"))
            .stdin(Stdio::piped())
            .stdout(File::create(&output)?)
            .spawn()?;
        // Each request can contain a complete logical environment. Send them
        // one at a time and retain the small verdict transcript for diagnosis.
        let sent = (|| -> io::Result<()> {
            let mut stdin = BufWriter::new(child.stdin.take().expect("piped kernel input"));
            for (_, request, _) in &cases {
                serde_json::to_writer(&mut stdin, request)?;
                stdin.write_all(b"\n")?;
            }
            stdin.flush()
        })();
        let status = child.wait()?;
        if !status.success() {
            return Err(io::Error::other(format!(
                "Lean kernel reference exited with {status}"
            )));
        }
        sent?;
        fs::read_to_string(&output)
    };
    let answers = match run() {
        Ok(answers) => answers,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let answers = answers.lines().collect::<Vec<_>>();
    if answers.len() != cases.len() {
        eprintln!(
            "error: {} kernel answers for {} requests",
            answers.len(),
            cases.len()
        );
        return false;
    }
    let mut disagreements = 0;
    let mut accepted = 0;
    let mut contextual = 0;
    for (i, ((name, request, expected), answer)) in cases.iter().zip(answers).enumerate() {
        let rust = check(request);
        let lean = serde_json::from_str::<serde_json::Value>(answer)
            .ok()
            .and_then(|j| j.get("accept").and_then(|a| a.as_bool()));
        accepted += usize::from(rust.is_ok());
        // Check the identical judgement without allocating its outer lambda/Pi
        // wrappers. Lean still receives and checks the original closed request.
        let (mut term, mut ty) = (&request.term, &request.r#type);
        let mut domains = vec![];
        while let (
            Term::Lam {
                domain: td,
                body: tb,
            },
            Term::Pi {
                domain: yd,
                body: yb,
            },
        ) = (term, ty)
        {
            if td != yd {
                break;
            }
            domains.push((**td).clone());
            (term, ty) = (tb, yb);
        }
        if !domains.is_empty() {
            contextual += 1;
            let scoped = proverb_core::proof_kernel::CheckedLogicEnv::with_inductives(
                &request.inductives,
                request.definitions.clone(),
            )
            .and_then(|mut env| env.check_in_context(&domains, term, ty));
            if scoped.is_ok() != rust.is_ok() {
                disagreements += 1;
                eprintln!(
                    "kernel context case {} {name}: closed {rust:?}, context {scoped:?}",
                    i + 1
                );
            }
        }

        if lean != Some(rust.is_ok()) || expected.is_some_and(|e| rust.is_ok() != e) {
            disagreements += 1;
            eprintln!(
                "kernel case {} {name}: expected {expected:?}, Rust {rust:?}, Lean {answer}",
                i + 1
            );
        }
    }
    println!(
        "proof kernel: {} terms, {accepted} Rust-accepted terms rechecked by Lean, {disagreements} disagreements",
        cases.len()
    );
    println!(
        "proof kernel contexts: {contextual} matching lambda/Pi prefixes also checked directly"
    );
    disagreements == 0
}
