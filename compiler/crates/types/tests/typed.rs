//! The typed trees handed to elaboration (`proverb-typed`).

use proverb_resolve::{PackageSource, parse_all, resolve, resolve_beside};
use proverb_types::{check_beside_checked_std, check_beside_prefix, check_with_locals, typed_out};
use std::fs;
use std::path::PathBuf;

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Each `tests/typed/*.prvb` is one package; its trees, or why a
/// declaration has none, are recorded beside it as `.json`. Run with
/// `BLESS=1` to record what is produced now.
#[test]
fn typed_trees_are_as_recorded() {
    let mut wrong = Vec::new();
    let mut cases: Vec<PathBuf> = fs::read_dir(here().join("tests/typed"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    cases.sort();
    assert!(!cases.is_empty());
    for case in cases {
        // A file is a package of one module, as a script is (RFC 0026).
        let resolved = resolve(vec![PackageSource::read_file(&case).unwrap()]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        // the library's own trees are `std_coverage_is_as_recorded`'s
        let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut out = String::new();
        for (_, tree) in typed_out::emit_all(&resolved, &checked) {
            match tree {
                Ok(decl) => out += &serde_json::to_string_pretty(&decl).unwrap(),
                Err(why) => out += &format!("no tree: node {}: {}", why.node, why.what),
            }
            out.push('\n');
        }
        let recorded = case.with_extension("json");
        if std::env::var_os("BLESS").is_some() {
            fs::write(&recorded, &out).unwrap();
        } else if fs::read_to_string(&recorded).unwrap_or_default() != out {
            wrong.push(format!("{}: differs; produced:\n{out}", recorded.display()));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// What of the accepted litmus corpus has no trees: each reason a
/// declaration has none, with its count, recorded in
/// `tests/typed/coverage.txt`. It moves as the emitter grows; record with
/// `BLESS=1`. The count of trees is left out: every new example changes it,
/// so any two branches that add one would conflict. A program with an error
/// before this stage is not counted here; `tests/litmus.txt`, of this crate
/// or of `proverb-resolve`, records it by name.
#[test]
fn litmus_coverage_is_as_recorded() {
    let mut programs = Vec::new();
    fn walk(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
        let mut entries: Vec<PathBuf> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                walk(&path, out);
            } else if path.to_string_lossy().ends_with(".accept.prvb") {
                out.push(path);
            }
        }
    }
    walk(&here().join("../../../litmus"), &mut programs);
    assert!(!programs.is_empty());
    // `checking_beside_the_prefix_is_checking_with_the_library` holds this
    // way of checking to the one that starts from the library's source.
    let target = proverb_target::Target::host();
    let std = proverb_resolve::StdPrefix::new(target, 0);
    let types = proverb_types::TypesPrefix::new(&std, 0);
    // the programs are independent: several at a time, read in order
    let stops = proverb_resolve::in_parallel(programs.len(), 0, |i| {
        let path = &programs[i];
        let sources = PackageSource::from_example(&fs::read_to_string(path).unwrap());
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        if resolved.errors() > 0 {
            return Vec::new();
        }
        let checked = check_beside_prefix(&types, &resolved, 1, true, target);
        if checked.errors() > 0 {
            return Vec::new();
        }
        let declarations = typed_out::emit_all(&resolved, &checked);
        assert!(!declarations.is_empty(), "{}", path.display());
        declarations
            .into_iter()
            .filter_map(|(_, tree)| tree.err())
            .collect()
    });
    let mut reasons = std::collections::BTreeMap::<String, usize>::new();
    for (path, stops) in programs.iter().zip(stops) {
        for why in stops {
            // `TYPED_WHY=<reason>` prints where each declaration with that reason stops
            if std::env::var("TYPED_WHY").is_ok_and(|w| w == why.what) {
                eprintln!("{}: node {}", path.display(), why.node);
            }
            *reasons.entry(why.what).or_default() += 1;
        }
    }
    let mut out = String::new();
    let mut by_count: Vec<_> = reasons.into_iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (what, n) in by_count {
        out += &format!("{n}: {what}\n");
    }
    let recorded = here().join("tests/typed/coverage.txt");
    if std::env::var_os("BLESS").is_some() {
        fs::write(&recorded, &out).unwrap();
    } else {
        assert_eq!(fs::read_to_string(&recorded).unwrap_or_default(), out);
    }
}

/// What of the standard library has a typed tree, and why the rest has
/// none. Elaboration takes the standard library's trees once.
#[test]
fn std_coverage_is_as_recorded() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut trees = 0usize;
    let mut reasons = std::collections::BTreeMap::<String, Vec<String>>::new();
    for (file, name, tree) in typed_out::emit_std_named(&resolved, &checked, 1) {
        match tree {
            Ok(_) => trees += 1,
            Err(why) => {
                // `TYPED_WHY=<reason>` prints each declaration with it, and where it stops
                if std::env::var("TYPED_WHY").is_ok_and(|w| w == why.what) {
                    let f = resolved.world.file(proverb_resolve::FileId(file));
                    let at = f.parsed.tree.node(why.node);
                    eprintln!("{name}: {}", at.text(&f.text).lines().next().unwrap_or(""));
                }
                reasons.entry(why.what).or_default().push(String::new())
            }
        }
    }
    let mut out = format!("trees: {trees}\n");
    let mut by_count: Vec<_> = reasons.into_iter().map(|(w, v)| (w, v.len())).collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (what, n) in by_count {
        out += &format!("{n}: {what}\n");
    }
    let recorded = here().join("tests/typed/std-coverage.txt");
    if std::env::var_os("BLESS").is_some() {
        fs::write(&recorded, &out).unwrap();
    } else {
        assert_eq!(fs::read_to_string(&recorded).unwrap_or_default(), out);
    }
}

#[test]
fn naming_a_function_reads_only_its_declaration() {
    use proverb_types::{
        FnId,
        record::{self, Dep},
    };
    let file = here().join("tests/typed/bound_member.prvb");
    let resolved = resolve(vec![PackageSource::read_file(&file).unwrap()]);
    let checked = check_beside_checked_std(&resolved, 2, true, proverb_target::Target::host());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let sigs = &checked.sigs;
    let mut seen = false;
    for (i, f) in sigs.fns.iter().enumerate() {
        let id = FnId(i as u32);
        let (path, reads) = record::scoped(|| typed_out::fn_path(&resolved, sigs, id));
        assert!(!reads.contains(&Dep::Whole), "{path}: {reads:?}");
        if path == "bound_member::call" {
            seen = true;
            let item = sigs.fn_of_item.iter().find(|(_, g)| **g == id).unwrap().0;
            assert_eq!(reads, [Dep::Fn(id), Dep::Item(*item)]);
        }
        if f.owner.is_some() {
            assert!(
                !reads.iter().any(|d| matches!(d, Dep::Item(_))),
                "{path}: {reads:?}"
            );
        }
    }
    assert!(seen);
}

#[test]
fn permission_indices_precede_fields_and_follow_their_use_site() {
    use proverb_typed::{DeclKind, ExprKind, LocalId, Ty};
    let source = "use std::perm::{Asset, Charter, Share};
        #[derive(!Discard)]
        struct Right<R: ?Discard + Charter, key: Asset<R>, stake: R> {
            owned: Share<R, key, stake>,
        }
        fn pass<R: ?Discard + Charter>(value: R, at: Asset<R>, right: Right<R, at, value>) -> Right<R, at, value> { right }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut seen = 0;
    for (_, tree) in typed_out::emit_all(&resolved, &checked) {
        let d = tree.unwrap();
        let check_indices = |ty, expected: [u32; 2]| {
            let Ty::Adt { indices, args, .. } = d.ty(ty) else {
                panic!("expected indexed type")
            };
            assert_eq!(args.len(), 1);
            assert_eq!(indices.len(), 2);
            for (&index, local) in indices.iter().zip(expected) {
                assert_eq!(d.term(index).kind, ExprKind::Local(LocalId(local)));
            }
        };
        match &d.kind {
            DeclKind::Struct(s) => {
                assert_eq!(s.indices.len(), 2);
                assert_eq!(s.locals.len(), 2);
                check_indices(s.fields[0].ty, [0, 1]);
                seen += 1;
            }
            DeclKind::Fn(f) => {
                // `value: R` and `at: Asset<R>` are logical parameters,
                // listed with the generic ones; the record stays a parameter
                let generic: Vec<_> = f.generic.iter().map(|(x, _)| *x).collect();
                assert_eq!(generic, [LocalId(0), LocalId(1)]);
                assert_eq!(f.params.len(), 1);
                check_indices(f.params[0].ty, [1, 0]);
                check_indices(f.ret, [1, 0]);
                seen += 1;
            }
            _ => {}
        }
    }
    assert_eq!(seen, 2);
    let bad = source.replace("right: Right<R, at, value>", "right: Right<R, value, at>");
    let resolved = resolve(PackageSource::from_example(&bad));
    let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
    assert!(
        checked.render(&resolved).contains("P0200"),
        "{}",
        checked.render(&resolved)
    );
}

#[test]
fn a_mixed_return_keeps_each_proof_on_its_own_component() {
    use proverb_typed::{DeclKind, ExprKind, Ty};
    // Even when the written results have the same order, the exported
    // body must describe the evidence supplied, not the evidence required.
    for (values, order) in [("a, b", [0, 1, 2]), ("b, a", [0, 2, 1])] {
        let source = format!(
            "fn pair(x: u32, a: @(x > 0), b: @(x < 42)) ->
        (y: u32, first: @(x > 0), second: @(x < 42)) {{ (x, {values}) }}"
        );
        let r = resolve(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let checked = check_beside_checked_std(&r, 1, true, proverb_target::Target::host());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let mut seen = false;
        for (_, tree) in typed_out::emit_all(&r, &checked) {
            let d = tree.unwrap();
            let DeclKind::Fn(f) = &d.kind else { continue };
            let block = f.body.as_ref().unwrap();
            let tail = block.tail.as_ref().unwrap();
            assert_eq!(block.ty, tail.ty);
            let Ty::Tuple(types) = d.ty(block.ty) else {
                panic!()
            };
            let ExprKind::Tuple(parts) = &tail.kind else {
                panic!()
            };
            assert_eq!(types.len(), 3);
            for i in 0..3 {
                assert_eq!(types[i], parts[i].ty);
                assert_eq!(types[i], f.params[order[i]].ty);
            }
            assert!(matches!(d.ty(types[1]), Ty::Proof(_)));
            assert!(matches!(d.ty(types[2]), Ty::Proof(_)));
            assert_ne!(types[1], types[2]);
            seen = true;
        }
        assert!(seen);
    }
}

#[test]
fn logic_record_shorthand_preserves_the_proof_binder() {
    let source = "use foundation::logical::Nat;
        #[derive(Logical, Copy)]
        struct Slot { index: Nat, live: @(index === 1) }
        logic fn pack(index: Nat, live: @(index === 1)) -> Slot {
            Slot { index, live }
        }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut seen = false;
    for (_, tree) in typed_out::emit_all(&resolved, &checked) {
        let d = tree.unwrap();
        if let proverb_typed::DeclKind::LogicFn(f) = &d.kind {
            let proverb_typed::ExprKind::Struct { fields, .. } =
                &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind
            else {
                panic!("expected a logical record")
            };
            assert!(matches!(d.ty(fields[1].1.ty), proverb_typed::Ty::Proof(_)));
            seen = true;
        }
    }
    assert!(seen);
}

#[test]
fn index_a_snapshot_from_the_quantified_type() {
    for (shape, bound) in [("[T; N]", "N"), ("[T]", "length(snapshots(y))")] {
        let source = format!(
            r#"
use foundation::logical::{{subst, length, snapshots}};
fn probe<T: ?Discard + ?Send, const N: usize>() {{
    let law: @(forall |y: Snap<{shape}>| forall |i: Nat| i < {bound} ==> y[i] === y[i]) =
        |y, i, h| {{
            let same: @(i === i) = _;
            subst(same, |_n: Nat| y[i] === y[i], _)
        }};
}}
"#
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let trees = typed_out::emit_all(&resolved, &checked);
        assert!(!trees.is_empty());
        for (_, tree) in trees {
            tree.unwrap();
        }
    }
}
