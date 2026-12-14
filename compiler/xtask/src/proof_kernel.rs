//! Compare explicit proof terms with Lean's actual kernel, including every
//! Rust-accepted term. No core-search verdict substitutes for a certificate.
use proverb_core::proof_kernel::{CheckedLogicEnv, Request, Term, check, corpus};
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
    let mut cases = corpus::requests(generated)
        .into_iter()
        .map(|(n, r, e)| (n, r, Some(e)))
        .chain(
            corpus::arbitrary(generated)
                .into_iter()
                .map(|(n, r)| (n, r, None)),
        )
        .collect::<Vec<_>>();
    let Some(source) = source_requests(root) else {
        return false;
    };
    cases.extend(source.into_iter().map(|(n, r, e)| (n, r, Some(e))));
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
            let scoped =
                proverb_core::proof_kernel::CheckedLogicEnv::new(request.definitions.clone())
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

/// Recheck the exact logical environment emitted from source, including opaque
/// file boundaries. This checks core certificates, not source preservation.
pub(crate) fn source_requests(root: &Path) -> Option<Vec<(String, Request, bool)>> {
    let mut cases = Vec::new();
    for fixture in [
        "logical-source.prvb",
        "generic-proofs.prvb",
        "generic-logical-models.prvb",
        "generic-trait-certificates.prvb",
        "generic-concrete-certificates.prvb",
        "generic-member-certificates.prvb",
        "generic-own-operation-contracts.prvb",
        "own-operation-dependent.prvb",
        "generic-max.prvb",
        "generic-max-u32.prvb",
        "generic-implementation-laws.prvb",
        "generic-implementation-contracts.prvb",
        "generic-implementation-member-contracts.prvb",
        "generic-implementation-runtime-default.prvb",
        "generic-implementation-defaults.prvb",
        "primitive-comparison-contracts.prvb",
        "exact-disequality.prvb",
        "match-tag-requirement.prvb",
        "enum-library-contracts.prvb",
        "generic-recursive-contracts.prvb",
        "generic-recursive-member.prvb",
        "generic-mutual-contracts.prvb",
        "generic-max-method.prvb",
        "fact-proofs.prvb",
        "logical-unfolding.prvb",
        "unfold-equations.prvb",
        "generic-unfold-equations.prvb",
        "generic-proof-sequence.prvb",
        "generic-proof-control.prvb",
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
        "snapshot-signatures.prvb",
        "snapshot-reads.prvb",
        "snapshot-self-witness.prvb",
        "generic-struct-models.prvb",
        "generic-enum-models.prvb",
        "generic-enum-matches.prvb",
        "named-enum-arm.prvb",
        "typed-call-requirement.prvb",
        "generic-call-requirement.prvb",
        "generic-member-requirement.prvb",
        "loop-call-requirement.prvb",
        "loop-mutable-finals.prvb",
        "typed-mutable-finals.prvb",
        "borrowed-typed-requirement.prvb",
        "guarded-bool-match.prvb",
        "scalar-match.prvb",
        "borrowed-scalar-match.prvb",
        "character-match-proofs.prvb",
        "borrowed-enum-proofs.prvb",
        "enum-arm-move.prvb",
        "guarded-enum-match.prvb",
        "generic-enum-loops.prvb",
        "generic-enum-joins.prvb",
        "generic-bare-model-contracts.prvb",
        "generic-logical-if.prvb",
        "generic-logical-match.prvb",
        "generic-logical-forall.prvb",
        "logical-value-parameters.prvb",
        "opaque-lifetime.prvb",
        "generic-overwrite.prvb",
        "generic-diverging-initializers.prvb",
        "generic-explicit-model.prvb",
        "generic-proposition-proofs.prvb",
        "generic-recursive-proposition.prvb",
        // Pure logical arms have no runtime source-fact map. Their scoped
        // evidence belongs in this kernel corpus, not the arithmetic adapter.
        "logical-enum-evidence.prvb",
        "logical-struct-models.prvb",
        "logical-helper-identity.prvb",
    ] {
        let text =
            fs::read_to_string(root.join("compiler/crates/elab/tests").join(fixture)).ok()?;
        cases.extend(source_requests_for(&text)?);
    }
    Some(cases)
}
fn source_requests_for(text: &str) -> Option<Vec<(String, Request, bool)>> {
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    if resolved.errors() + checked.errors() != 0 {
        eprintln!("{}{}", resolved.render(), checked.render(&resolved));
        return None;
    }
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    if !elaborated.diags.is_empty() {
        eprintln!("{}", elaborated.render(&resolved));
        return None;
    }
    if elaborated.program.logical_definitions.is_empty()
        || proverb_core::check_program(&elaborated.program).is_err()
    {
        eprintln!("source proof fixture produced no checked logical definitions");
        return None;
    }
    let request = Request {
        inductives: vec![],
        definitions: elaborated.program.logical_definitions.clone(),
        reserved: vec![],
        term: Term::Constant {
            name: "True.intro".into(),
            levels: vec![],
        },
        r#type: Term::Constant {
            name: "True".into(),
            levels: vec![],
        },
    };
    let mut forged = request.clone();
    forged.definitions[0].value = Term::Constant {
        name: "True.intro".into(),
        levels: vec![],
    };
    let mut cases = vec![
        (
            "source file definitions and dependent exports".into(),
            request,
            true,
        ),
        ("forged source file body".into(), forged, false),
    ];
    let mut kernel = CheckedLogicEnv::new(elaborated.program.logical_definitions.clone()).ok()?;
    for implementation in &elaborated.program.generics.impls {
        let Some(witness) = &implementation.logical_witness else {
            continue;
        };
        let trait_decl = elaborated
            .program
            .generics
            .traits
            .iter()
            .find(|t| t.name == implementation.application.name)?;
        let interface = trait_decl.logical_interface.as_ref()?;
        let family_type = proverb_core::logical_witness::checked_interface_type(
            &mut kernel,
            trait_decl,
            interface,
        )
        .ok()?;
        let witness_type =
            proverb_core::logical_witness::implementation_type(&elaborated.program, implementation)
                .ok()?;
        let request = |term, r#type| Request {
            inductives: vec![],
            definitions: elaborated.program.logical_definitions.clone(),
            reserved: vec![],
            term,
            r#type,
        };
        cases.push((
            format!("source {} logical interface", implementation.name),
            request(interface.clone(), family_type),
            true,
        ));
        cases.push((
            format!("source {} logical witness", implementation.name),
            request(witness.clone(), witness_type.clone()),
            true,
        ));
        cases.push((
            format!("source {} forged logical witness", implementation.name),
            request(Term::Nat { value: "42".into() }, witness_type),
            false,
        ));
    }
    let mut targets: Vec<_> = elaborated
        .program
        .fns
        .iter()
        .map(|f| (f, proverb_core::generics::environment::Scope::default()))
        .chain(elaborated.program.generics.functions.iter().map(|g| {
            (
                &g.definition,
                proverb_core::generics::environment::Scope {
                    parameters: g.parameters.clone(),
                    bounds: g.bounds.clone(),
                    ..Default::default()
                },
            )
        }))
        .collect();
    for declaration in &elaborated.program.generics.traits {
        let scope = proverb_core::generics::declarations::trait_scope(declaration);
        targets.extend(declaration.members.iter().map(|m| {
            (
                &m.definition,
                proverb_core::generics::calls::member_scope(&scope, m),
            )
        }));
    }
    for implementation in &elaborated.program.generics.impls {
        let scope = proverb_core::generics::declarations::impl_scope(implementation);
        targets.extend(implementation.members.iter().map(|m| {
            (
                &m.definition,
                proverb_core::generics::calls::member_scope(&scope, m),
            )
        }));
    }
    for (f, scope) in targets {
        let (parameters, bounds) = (scope.parameters.as_slice(), scope.bounds.as_slice());
        let Some(post) = &f.typed_postcondition else {
            continue;
        };
        let request = |term, r#type| Request {
            inductives: vec![],
            definitions: elaborated.program.logical_definitions.clone(),
            reserved: vec![],
            term,
            r#type,
        };
        if let Some((term, ty)) = proverb_core::typed_postcondition::requirement_terms_in(
            &elaborated.program,
            f,
            parameters,
            bounds,
        )
        .ok()?
        {
            cases.push((
                format!("source {} entry requirement", f.name),
                request(term, ty),
                true,
            ));
        }
        if f.body.is_none() {
            let (term, r#type) = proverb_core::typed_postcondition::declaration_terms_in(
                &elaborated.program,
                f,
                parameters,
                bounds,
            )
            .ok()?;
            cases.push((
                format!("source {} required member predicate", f.name),
                Request {
                    inductives: vec![],
                    definitions: elaborated.program.logical_definitions.clone(),
                    reserved: vec![],
                    term,
                    r#type,
                },
                true,
            ));
            continue;
        }
        let (signature, goal) = proverb_core::typed_postcondition::obligation_in(
            &elaborated.program,
            f,
            post,
            parameters,
            bounds,
        )
        .ok()?;
        let (condition, proof) = proverb_core::typed_postcondition::instantiated_terms_in(
            &elaborated.program,
            parameters,
            bounds,
            post,
        )
        .ok()?;
        cases.push((
            format!("source {} predicate", f.name),
            request(condition, signature),
            true,
        ));
        cases.push((
            format!("source {} actual-body certificate", f.name),
            request(proof.clone(), goal),
            true,
        ));
        let mut changed = f.clone();
        changed.body = Some(proverb_core::Stmt::Ret(
            proverb_core::Operand::Nat(7),
            vec![],
        ));
        let (_, changed_goal) = proverb_core::typed_postcondition::obligation_in(
            &elaborated.program,
            &changed,
            post,
            parameters,
            bounds,
        )
        .ok()?;
        cases.push((
            format!("source {} changed-body stale certificate", f.name),
            request(proof, changed_goal),
            false,
        ));
    }
    Some(cases)
}
