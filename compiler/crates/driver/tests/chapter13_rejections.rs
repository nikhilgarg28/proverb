//! Source acceptance and selected diagnostic locations, independent of
//! any other compiler. The gap list also records deferred language features.
#[path = "common/workspace.rs"]
#[allow(dead_code)]
mod workspace;

use proverb_testkit::litmus;
use std::path::Path;
use std::process::{Command, Output};

fn check(path: &Path, flags: &[&str]) -> Output {
    let cache = workspace::Workspace::new();
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .env("PROVERB_CACHE_DIR", &cache.0)
        .args(["check", "--threads", "1"])
        .args(flags)
        .arg(path)
        .output()
        .unwrap()
}

/// At these sites a general rejection, or even the right code on a
/// different statement, is a regression. Use the same marks as testkit.
fn marked(name: &str) -> bool {
    matches!(
        name,
        "core-case-consume/linear-payload-not-dropped.reject.prvb"
            | "core-semantics/linear-double-move.reject.prvb"
            | "core-semantics/plain-join-read.reject.prvb"
            | "fn-accessor/accessor-result-and-its-argument.reject.prvb"
            | "fn-accessor/alias-lasts-at-an-overlapping-result.reject.prvb"
            | "fn-accessor/alias-of-local-returned.reject.prvb"
            | "fn-accessor/alias-part-and-held-part.reject.prvb"
            | "fn-accessor/dependent-field-through-alias.reject.prvb"
            | "fn-accessor/exclusive-alias-and-held-place.reject.prvb"
            | "fn-accessor/exclusive-alias-and-place-both-shared.reject.prvb"
            | "fn-accessor/shared-alias-and-exclusive-place.reject.prvb"
            | "gen-impl/member-contract-matching.reject.prvb"
            | "gen-impl/member-contract-matching-variant-3.reject.prvb"
            | "life-lend/captured-model.reject.prvb"
            | "logic-fn/create-is-not-a-term.reject.prvb"
            | "logic-fn/higher-order-parameter-domains.reject.prvb"
            | "logic-unreachable/runtime-empty-match-variant-3.reject.prvb"
            | "perm-struct/entry-runtime-type.reject.prvb"
            | "perm-struct/logic-reference-receiver.reject.prvb"
            | "range-loops/restated-stronger.reject.prvb"
            | "type-numeric/accessor-dependent-parent.reject.prvb"
            | "type-numeric/accessor-forward.reject.prvb"
            | "type-numeric/accessor-replacement.reject.prvb"
            | "type-numeric/tuple-accessor.reject.prvb"
            | "types-logical/model-observers-fixed.reject.prvb"
            | "types-logical/model-observers-fixed-variant-2.reject.prvb"
            | "types-logical/snapshot-not-runtime-result.reject.prvb"
            | "types-param/generic-discards-param.reject.prvb"
            | "types-param/param-used-twice.reject.prvb"
            | "unfold-term/open-through-callee.reject.prvb"
            | "unfold-term/open-wrong-application.reject.prvb"
            | "unfold-term/restate-wrong-application.reject.prvb"
            | "values-alias/alias-left-moved-out.reject.prvb"
            | "values-alias/alias-shared-moved-out.reject.prvb"
            | "values-local/read-before-assigned.reject.prvb"
            | "values-match/named-arm-proofs-variant-4.reject.prvb"
    )
}

/// The `--json` diagnostics of `proverb check` carry each mark.
fn check_marks(name: &str, text: &str, output: &[u8]) -> Option<String> {
    let output = String::from_utf8_lossy(output);
    let diagnostics: Vec<serde_json::Value> = output
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    // Maybe<T> requires Discard by default. This signature fails before
    // the body. The relaxed declaration is tested separately below.
    let marks = if name == "core-case-consume/linear-payload-not-dropped.reject.prvb" {
        vec![("P0225".to_owned(), 7)]
    } else {
        litmus::marks(text)
    };
    assert!(!marks.is_empty(), "{name} has no diagnostic marks");
    for (code, line) in marks {
        if !diagnostics
            .iter()
            .any(|d| d["severity"] == "error" && d["code"] == code && d["primary"]["line"] == line)
        {
            return Some(format!(
                "{name} expected {code} on line {line}, got {output}"
            ));
        }
    }
    None
}

/// Check rejection files under the current rules. In process the library is
/// loaded once; the marked sites and the case below also go through
/// `proverb check`, its exit status and its JSON diagnostics.
#[test]
fn chapter13_rejects_negative_inputs() {
    let paths = litmus::rejected();
    assert!(paths.len() >= 100, "missing rejection corpus");
    let outcomes = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        let path = &paths[i];
        let text = std::fs::read_to_string(path).unwrap();
        let name = litmus::name(path);
        // The later match decision consumes the scrutinee in every
        // arm. See issues/chapter13-migration-expectations.md and the
        // negative control for using it afterwards.
        if name == "core-case-consume/generic-enum-matched.reject.prvb" {
            let new = check(path, &["--json"]);
            return (!new.status.success()).then(|| format!("{name} should consume every arm"));
        }
        // RFC 0115 lets foreign code lend a `&mut u32`, and ordinary code call
        // an `extern fn` pointer. The examples change when the RFC is accepted.
        if matches!(
            name.as_str(),
            "conservative-extern/borrow.reject.prvb"
                | "trust-abi/extern-fn-call-untrusted.reject.prvb"
        ) {
            return litmus::erased(&text)
                .all()
                .next()
                .is_some()
                .then(|| format!("{name} should be accepted"));
        }
        // Which generic parameters take an unsized type isn't decided (issue
        // 948): the library itself writes `Ref<k, [T]>`.
        if name == "types-static/unsized-type-argument.reject.prvb" {
            return litmus::erased(&text)
                .all()
                .next()
                .is_some()
                .then(|| format!("{name} should be accepted"));
        }
        if marked(&name) {
            let new = check(path, &["--json"]);
            if new.status.code() == Some(1) {
                return check_marks(&name, &text, &new.stdout);
            }
            return Some(format!(
                "{name} exited with {}: {}",
                new.status,
                String::from_utf8_lossy(&new.stderr)
            ));
        }
        // RFC 0246 is accepted and not built: a logic fn on a runtime type
        // may still take bare `self`. Its build removes these.
        if matches!(
            name.as_str(),
            "logic-capture/runtime-receiver.reject.prvb"
                | "logic-capture/trait-receiver.reject.prvb"
        ) {
            return litmus::erased(&text)
                .all()
                .next()
                .is_some()
                .then(|| format!("{name} is now rejected: remove it from this list"));
        }
        // `int64_t`, which an `i64` is in C, is `long long` on macOS.
        if name == "trust-import/fixed-width-for-c-name.reject.prvb" && cfg!(target_os = "macos") {
            return None;
        }
        // In process a program keeps its file and visibility boundaries,
        // which a single-file package would collapse, and its package name `example`;
        // litmus_marks records where each mark stands.
        litmus::erased(&text)
            .all()
            .next()
            .is_none()
            .then(|| format!("{name} was accepted"))
    });
    let differences: Vec<_> = outcomes.into_iter().flatten().collect();
    assert!(
        differences.is_empty(),
        "unexpected source results: {differences:?}"
    );
}

/// The decided examples predate checking Fungible at the declaration
/// and allowing repeated shared loans. Pin the actual failure separately
/// until the examples are revised (M1-936 and M1-944).
#[test]
fn permission_diagnostics_identify_the_invalid_declaration_or_call() {
    for (file, site, code) in [
        (
            "perm-fungible/record-requirement-fungible-variant-3.reject.prvb",
            "needs(value: &CapturedRight<R, key>)",
            "P0266",
        ),
        (
            "perm-fungible/record-requirement-law-bounds-variant-2.reject.prvb",
            "needs(value: &CapturedRight<R, key>)",
            "P0266",
        ),
        (
            "perm-charter/opaque-keys-asset-variant-3.reject.prvb",
            "Asset<Missing>",
            "P0225",
        ),
        (
            "perm-record/shared-permission-tuples-variant-3.reject.prvb",
            "(Alive<j>, u32)",
            "P0266",
        ),
        (
            "perm-record/shared-permission-tuples.reject.prvb",
            "pair<k, j>();",
            "P0224",
        ),
        (
            "perm-record/shared-permission-tuples-variant-4.reject.prvb",
            "identity(41)",
            "P0312",
        ),
    ] {
        let path = litmus::root().join(file);
        let source = std::fs::read_to_string(&path).unwrap();
        let line = source.lines().position(|s| s.contains(site)).unwrap() + 1;
        let out = check(&path, &["--json"]);
        assert!(!out.status.success());
        let text = String::from_utf8_lossy(&out.stdout);
        let errors: Vec<_> = text
            .lines()
            .map(|s| serde_json::from_str::<serde_json::Value>(s).unwrap())
            .filter(|d| d["severity"] == "error")
            .collect();
        assert_eq!(errors.len(), 1, "{file}: {text}");
        assert_eq!(errors[0]["code"], code, "{file}: {text}");
        assert_eq!(errors[0]["primary"]["line"], line, "{file}: {text}");
    }
}

/// Closing ordinary source definitions must preserve written openings,
/// equations obtained through holes and restatements in signatures.
#[test]
fn chapter13_accepts_explicit_unfolding() {
    let mut count = 0;
    for entry in std::fs::read_dir(litmus::root().join("unfold-term")).unwrap() {
        let path = entry.unwrap().path();
        if !path.to_string_lossy().ends_with(".accept.prvb") {
            continue;
        }
        // Tracked gaps and multi-file programs are checked by the tests below.
        let text = std::fs::read_to_string(&path).unwrap();
        if litmus::file_starts(&text).len() > 1 || gap(&litmus::name(&path)) {
            continue;
        }
        let result = check(&path, &[]);
        assert!(
            result.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&result.stderr)
        );
        count += 1;
    }
    assert!(count >= 7, "missing unfolding controls");
}

/// Every single-file positive must compile or match its tracked gap.
/// Require removal of resolved entries, so another failure cannot replace
/// an improvement undetected. Keep multi-file packages out of this list.
/// Checked in process like the rejections; the unfolding controls above
/// go through `proverb check`.
#[test]
fn chapter13_single_file_acceptances() {
    let paths: Vec<_> = litmus::accepted()
        .into_iter()
        .filter(|path| litmus::file_starts(&std::fs::read_to_string(path).unwrap()).len() == 1)
        .collect();
    assert!(paths.len() >= 231, "missing single-file positives");
    let results = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        let path = &paths[i];
        let text = std::fs::read_to_string(path).unwrap();
        let report = litmus::erased(&text);
        let error = report.all().next()?;
        Some(format!("{} {}", litmus::name(path), error.code))
    });
    let mut gaps: Vec<_> = results.into_iter().flatten().collect();
    gaps.sort();
    assert_eq!(
        gaps.join("\n"),
        include_str!("chapter13_positive_gaps.txt").trim_end()
    );
}

/// Preserve every module and run the full source checker in process.
/// Every multi-file positive must check or match its tracked gap, removed
/// once it checks.
#[test]
fn chapter13_multi_file_acceptances() {
    let mut count = 0;
    let mut gaps = Vec::new();
    let mut failures = Vec::new();
    for path in litmus::accepted() {
        let text = std::fs::read_to_string(&path).unwrap();
        if litmus::file_starts(&text).len() < 2 {
            continue;
        }
        count += 1;
        let name = litmus::name(&path);
        let report = litmus::erased(&text);
        if let Some(error) = report.all().next() {
            gaps.push(format!("{name} {}", error.code));
            failures.push(format!("{name}: {}", error.rendered));
        }
    }
    assert!(count >= 11, "missing multi-file positives");
    gaps.sort();
    assert_eq!(
        gaps.join("\n"),
        include_str!("chapter13_multi_file_gaps.txt").trim_end(),
        "{}",
        failures.join("\n")
    );
}

/// Whether a positive is a tracked gap, single-file or multi-file.
fn gap(name: &str) -> bool {
    include_str!("chapter13_positive_gaps.txt")
        .lines()
        .chain(include_str!("chapter13_multi_file_gaps.txt").lines())
        .any(|l| l.split(' ').next() == Some(name))
}

/// Two name-binding positives added two `u32` results with no contract,
/// which overflow checking rejects; the examples now compare instead
/// (M1-139). The original sources still reject, at the `+`.
#[test]
fn unproved_sums_in_the_original_name_binding_examples_reject() {
    let originals = [
        (
            "// file: dep/math/f.prvb\npub fn one() -> u32 { 1 }\n// file: app/main.prvb\nuse dep::math as m;\nuse dep::math::{one};\nfn f() -> u32 { m::one() + one() }\n",
            3,
        ),
        (
            "// file: app/io/f.prvb\npub(pkg) fn flush() -> u32 { 0 }\n// file: app/main.prvb\nuse app::io;\nfn f() -> u32 { let io = 7u32; io::flush() + io }\n",
            2,
        ),
    ];
    for (text, line) in originals {
        let report = litmus::report(text);
        let errors = report.all().collect::<Vec<_>>();
        assert_eq!(errors.len(), 1, "{text}");
        assert_eq!(errors[0].code, "P0312", "{text}");
        assert!(errors[0].message.contains("pow2(32)"), "{text}");
        let main = litmus::file_starts(text).last().unwrap().1;
        assert_eq!(errors[0].line, Some(main + line), "{text}");
    }
}

/// A proof `linear` does not find says why it stopped
/// (`logic.hole.linear.fail`): the cap and its value, or the products it
/// read as unknowns.
#[test]
fn a_failed_arithmetic_proof_says_why_it_stopped() {
    let dir = std::env::temp_dir().join(format!("proverb-linear-why-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let params = (0..66)
        .map(|i| format!("x{i}: u32"))
        .collect::<Vec<_>>()
        .join(", ");
    let sum = (0..66)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(" + ");
    let cases = [
        (
            format!("fn f({params}) {{ let h = prove!({sum} < 1); }}\nfn main() {{}}"),
            "`linear` stopped at its limit of 64 atoms",
        ),
        (
            "fn f(a: u32, b: u32) { let h = prove!(a * b < 1); }\nfn main() {}".to_owned(),
            "`linear` read 1 product, quotient or remainder of non-numeral terms as unknowns",
        ),
        (
            "fn f(a: u32, b: u32) { let h = prove!(a * b < 1) by linear; }\nfn main() {}"
                .to_owned(),
            "`linear` read 1 product, quotient or remainder of non-numeral terms as unknowns",
        ),
        // an index names the access, and still says why
        (
            "fn f(a: &[u32], i: usize, j: usize) -> u32 needs(@(0 < j)) { a[i / j] }\nfn main() {}"
                .to_owned(),
            "`linear` read 1 product, quotient or remainder of non-numeral terms as unknowns",
        ),
        // a proof in a logic fn is checked on another path
        (
            "logic fn f(x: Nat, y: Nat, h: @(x < y)) -> @(x * y < 5) { _ }\nfn main() {}"
                .to_owned(),
            "`linear` read 1 product, quotient or remainder of non-numeral terms as unknowns",
        ),
    ];
    for (i, (text, why)) in cases.iter().enumerate() {
        let path = dir.join(format!("case{i}.prvb"));
        std::fs::write(&path, text).unwrap();
        let out = check(&path, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{text}");
        assert!(err.contains("error[P0312]"), "{err}");
        assert!(err.contains(why), "{err}");
        assert!(
            err.contains("state the step with `by` or as a named fact"),
            "{err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// Where the facts contradict each other, a proof that is not found is told
/// to be `unreachable(_)` (`logic.unreachable.logic`), which is accepted.
#[test]
fn a_failed_proof_in_an_impossible_place_names_unreachable() {
    let dir = std::env::temp_dir().join(format!("proverb-impossible-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.prvb");
    let advice = "contradict each other, so this case can't happen; write `unreachable(_)` for it";
    let in_an_arm = "#[derive(Logical, Copy)]\nenum E { A, B }\n\
         logic fn f(e: E, h: @(!(e === E::B))) -> @(e === E::A) {\n\
             match e { E::A => _, E::B => $ }\n}\nfn main() {}\n";
    let arithmetic = "logic fn f(n: Nat, m: Nat, h: @(n < 0)) -> @(m < 5) { $ }\nfn main() {}\n";
    let at_run_time = "fn f(n: u32, m: u32) needs(@(n < 3), @(5 < n)) { let h: @(m < 5) = $; }\n\
         fn main() {}\n";
    for text in [in_an_arm, arithmetic, at_run_time] {
        std::fs::write(&path, text.replace('$', "_")).unwrap();
        let out = check(&path, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{text}");
        assert!(err.contains("error[P0312]"), "{err}");
        assert!(err.contains(advice), "{err}");
        std::fs::write(&path, text.replace('$', "unreachable(_)")).unwrap();
        let out = check(&path, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // facts that agree get the general advice
    std::fs::write(
        &path,
        "logic fn f(n: Nat, h: @(n < 7)) -> @(n < 5) { _ }\nfn main() {}\n",
    )
    .unwrap();
    let out = check(&path, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("error[P0312]"), "{err}");
    assert!(!err.contains("unreachable"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A proof of the wrong proposition passed to a logic call is the
/// program's error, not the compiler's (`logic.prop`): P0312 at the
/// definition that passes it.
#[test]
fn a_proof_of_the_wrong_proposition_is_a_source_error() {
    let dir = std::env::temp_dir().join(format!("proverb-wrong-proof-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.prvb");
    std::fs::write(
        &path,
        "logic fn need(n: Nat, h: @(n === 0)) -> @(n === 0) { h }\n\
         logic fn bad(n: Nat) -> @(n === 0) { need(n, prove(n === n)) }\n\
         fn main() {}\n",
    )
    .unwrap();
    let out = check(&path, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        err.contains("error[P0312]: a proof in this definition does not prove"),
        "{err}"
    );
    assert!(err.contains("main.prvb:2:1"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Both bounds follow in every arm. Neither an unknown constructor nor
/// a nested payload authorizes search to enumerate those arms.
#[test]
fn holes_do_not_split_unknown_values() {
    for (source, line) in [
        (
            r#"#[derive(Logical)]
enum Side { Left, Right }
logic fn bounded(s: Side, n: Nat,
  h: @(match s { Side::Left => n === 1, Side::Right => n === 2 }))
  -> @(n <= 2) { _ }
fn main() -> u32 { 0 }
"#,
            5,
        ),
        (
            r#"#[derive(Logical)]
enum Side { Left, Right }
logic fn bounded(o: Option<Option<Side>>, n: Nat,
  h: @(match o {
    Some(Some(Side::Left)) => n === 1,
    Some(Some(Side::Right)) => n === 2,
    Some(None) => n === 3,
    None => n === 4,
  })) -> @(n <= 4) { _ }
fn main() -> u32 { 0 }
"#,
            9,
        ),
    ] {
        let report = litmus::report(source);
        let errors = report.all().collect::<Vec<_>>();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0312");
        assert_eq!(errors[0].line, Some(line));
    }
}

/// A visible tag predicate for Empty cannot justify selecting Full, even
/// when replace returns the very same model.
#[test]
fn union_selection_requires_the_matching_tag() {
    let report = litmus::report(
        r#"use std::mem::{replace};
union Slot<T> { Empty, Full(T) }
fn take_full(s: &mut Slot<u32>) -> u32
    needs(@(match s { Slot::Full(_) => false, Slot::Empty => true }))
{
    match replace(&mut s, Slot::Empty) {
        Slot::Full(x) => x,
        Slot::Empty => unreachable(_),
    }
}
fn main() {}
"#,
    );
    let errors = report.all().collect::<Vec<_>>();
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].code, "P0312");
    assert_eq!(errors[0].line, Some(7));
}

/// Neither a predicate nor an equation selects a variant it does not fix,
/// or one of another value.
#[test]
fn union_selection_requires_a_fact_that_fixes_the_variant() {
    for needs in [
        "matches!(s, S::C)",
        "matches!(s, S::A(_) | S::B(_))",
        "matches!(r, S::A(_))",
        "s === S::B(3)",
        "r === S::A(3)",
        "matches!(s, S::A(_)) || 1 < 2",
        "!matches!(s, S::A(_))",
    ] {
        let report = litmus::report(&format!(
            r#"union S {{ A(u32), B(u32), C }}
fn payload(s: S, r: S) -> u32 needs(@({needs})) {{
    match s {{
        S::A(x) => x,
        S::B(_) => unreachable(_),
        S::C => unreachable(_),
    }}
}}
fn main() {{}}
"#
        ));
        let errors = report.all().collect::<Vec<_>>();
        assert_eq!(errors.len(), 1, "{needs}");
        assert_eq!(errors[0].code, "P0312", "{needs}");
    }
}

#[test]
fn a_repeated_trait_cannot_borrow_another_applications_proof() {
    let valid = include_str!("../../testkit/tests/source-runs/repeated-trait-proof.prvb");
    for source in [
        valid.replace("result === <T as Read<u64>>", "result === <T as Read<u32>>"),
        valid.replace("        29\n", "        28\n"),
    ] {
        assert_ne!(source, valid);
        let report = litmus::report(&source);
        let errors = report.all().collect::<Vec<_>>();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0312");
    }
}
