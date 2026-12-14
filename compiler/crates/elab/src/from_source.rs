//! A checked source package taken to one chapter 13 program: the typed trees
//! of the package and of the standard library, then elaboration of the whole
//! program. The driver's chapter 13 path and `cargo xtask pipeline` both
//! start here.

use proverb_core::chapter13 as c;
use proverb_resolve::Resolved;
use proverb_store::terms::Store;
use proverb_types::typed_out;

use crate::from_typed::{
    Env, FnOrigins, after_with_workers, elaborate, elaborate_program_with_origins,
};

/// Where a program stops before it is one chapter 13 program, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stop {
    /// `"typed trees"` or `"elaboration"`; in the standard library's
    /// check also `"the chapter 13 checker"`, or `"uses"`: it uses one
    /// that stops.
    pub stage: &'static str,
    pub why: String,
    /// A source error at a particular node.
    pub diagnostic: Option<(crate::from_typed::SourceError, proverb_typed::NodeId)>,
    /// A compiler bug, not a form left for later (P0907).
    pub internal: bool,
}

/// The chapter 13 program of a resolved, type-checked package (checked with
/// local types), for a target whose pointers are `pointer_width` bits, with
/// where each function's statements come from in the source.
///
/// Every declaration of the package must have a typed tree and elaborate.
/// The standard library is checked as a package of its own, once, by
/// [`std_declarations`]: each of its declarations has a tree, elaborates
/// and passes the chapter 13 checker, or is listed by
/// [`std_coverage`](crate::std_coverage) with why. A build leaves the
/// listed ones out; a listed declaration's users are listed too. The
/// program's terms are in `st`, a store over the prelude's
/// ([`c::new_store`]).
pub fn chapter13_program(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let mut decls = own_trees(resolved, checked)?;
    // The list is the standard library's check, made once by its test
    // (`std_declarations`); a build takes it as given and elaborates the
    // standard library only as part of the program.
    let source = Env::empty(pointer_width).source(&decls);
    for (_, path, tree) in typed_out::emit_std_named(resolved, checked) {
        if crate::std_coverage::listed(&path).is_some() {
            continue;
        }
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => {
                return Err(Stop {
                    stage: "typed trees",
                    why: format!("the standard library's `{path}`: {}", why.what),
                    diagnostic: None,
                    internal: false,
                });
            }
        }
    }
    let env = source.with(st, &decls);
    elaborate_program_with_origins(st, &env, &decls).map_err(|e| Stop {
        stage: "elaboration",
        why: e.to_string(),
        diagnostic: e.diagnostic.map(|d| (d, e.node)),
        internal: e.internal,
    })
}

/// The typed trees of a program's own declarations.
fn own_trees(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    collect_trees(typed_out::emit_all(resolved, checked))
}

fn collect_trees(trees: Vec<typed_out::Export>) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    let mut own = Vec::with_capacity(trees.len());
    for (file, tree) in trees {
        own.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            diagnostic: Some((
                crate::from_typed::SourceError {
                    file,
                    code: 900,
                    message: crate::from_typed::SourceMessage::Unsupported(why.what.clone().into()),
                    help: "This construct has no Chapter 13 translation yet.".to_owned(),
                },
                proverb_typed::NodeId(why.node),
            )),
            why: why.what,
            internal: false,
        })?);
    }
    Ok(own)
}

/// The typed trees of the standard library's covered declarations
/// (`std_not_covered.txt` lists those left out).
fn std_trees(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    let mut std = vec![];
    for (_, path, tree) in typed_out::emit_std_named(resolved, checked) {
        if crate::std_coverage::listed(&path).is_some() {
            continue;
        }
        std.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            why: format!("the standard library's `{path}`: {}", why.what),
            diagnostic: None,
            internal: false,
        })?);
    }
    Ok(std)
}

fn elaboration_stop(e: crate::from_typed::Unsupported) -> Stop {
    Stop {
        stage: "elaboration",
        why: e.to_string(),
        diagnostic: e.diagnostic.map(|d| (d, e.node)),
        internal: e.internal,
    }
}

/// Return the checked library and the very environment used to elaborate
/// it. Clients extend the latter with their own declarations ([`Env::with`]).
/// Both share the terms in `st` and the target of the typed declarations.
///
/// The standard library's covered declarations form one checked program,
/// after the prelude, every proof the checker found written in: what the
/// compiler is built with, so that no build checks it again
/// (`core.syntax.decls`). An error is a rejection that no one declaration
/// owns, as for [`std_declarations`].
pub fn std_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<(c::Program, Env), String> {
    let pointer_width = checked.sigs.target.pointer_width.bits();
    let std = std_trees(resolved, checked).map_err(|s| s.why)?;
    let env = Env::of(st, pointer_width, &std);
    let (program, _) = elaborate_program_with_origins(st, &env, &std)
        .map_err(|e| format!("the standard library does not elaborate: {e}"))?;
    let mut program = program.after(c::prelude());
    crate::from_typed::fill_holes(st, &mut program)
        .map_err(|e| format!("the standard library does not check: {e}"))?;
    Ok((program, env))
}

/// [`chapter13_program`] against the library and view made by
/// [`std_library`]: only the program's own declarations are elaborated, and they
/// follow the library. Check the result with
/// [`c::check::check_program_over`], with the library's admitted environment.
pub fn chapter13_program_after(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    elaborate_client(
        st,
        own_trees(resolved, checked)?,
        Some(&checked.sigs.identities),
        std_env,
        library,
        1.into(),
        None,
    )
}

/// Elaborate independent declarations against the same immutable environment.
pub fn chapter13_program_parallel(
    st: &mut Store,
    resolved: &Resolved,
    checked: impl Into<crate::from_typed::Exported>,
    std_env: &Env,
    library: &c::Program,
    schedule: proverb_work::Schedule<'_>,
    cache: Option<&mut crate::from_typed::ElaborationCache>,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let (checked, cache) = checked.into().consume(cache);
    let identities = checked.sigs.identities.clone();
    let own = collect_trees(typed_out::into_trees(resolved, checked))?;
    elaborate_client(
        st,
        own,
        Some(&identities),
        std_env,
        library,
        schedule,
        cache,
    )
}

fn elaborate_client(
    st: &mut Store,
    own: Vec<proverb_typed::TypedDecl>,
    identities: Option<&proverb_types::identity::Identities>,
    std_env: &Env,
    library: &c::Program,
    schedule: proverb_work::Schedule<'_>,
    cache: Option<crate::from_typed::Replay<'_>>,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let env = std_env.clone().source(&own).with(st, &own);
    after_with_workers(st, &env, &own, library, schedule, identities, cache)
        .map_err(elaboration_stop)
}

/// Each declaration of the standard library by its kind and canonical
/// path (see [`typed_out::emit_std_named`]), with
/// its typed tree when it has one, elaborates in the environment of the
/// others that do and passes the chapter 13 checker with them, or the
/// stage it stops at and why. An error is a rejection of the covered
/// standard library that no one declaration owns.
pub fn std_declarations(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<Vec<(String, Covered)>, String> {
    let named = typed_out::emit_std_named(resolved, checked);
    let supers = supertrait_impls(&named);
    let trees: Vec<_> = named
        .iter()
        .filter_map(|(_, _, t)| t.as_ref().ok())
        .cloned()
        .collect();
    let st = &mut c::new_store();
    let env = Env::of(st, pointer_width, &trees);
    let mut items = vec![];
    let mut out: Vec<_> = named
        .into_iter()
        .map(|(_, path, tree)| {
            let outcome = match tree {
                Err(why) => Err(("typed trees", why.what)),
                Ok(d) => match elaborate(st, &env, &d) {
                    Ok(e) => {
                        items.push(e);
                        Ok(d)
                    }
                    Err(e) => Err(("elaboration", e.to_string())),
                },
            };
            (path, outcome)
        })
        .collect();
    // A logic fn whose proofs the search does not find is not covered.
    for (name, why) in crate::from_typed::unfilled(st, &env, items) {
        if let Some((_, o)) = out.iter_mut().find(|(k, _)| *k == format!("fn {name}")) {
            *o = Err(("elaboration", why));
        }
    }
    uses_only_covered(&mut out, &supers);
    core_checks_covered(&mut out, &supers, pointer_width)?;
    Ok(out)
}

/// The covered declarations reach the chapter 13 checker as one program
/// with the prelude, filled by elaboration's search as a build fills it.
/// A declaration the checker rejects stops, with `"the chapter 13
/// checker"` as its stage, and so does every one that uses it; the rest
/// are checked again until the checker takes them all. A pass reports
/// every rejected body (`check_program_each`), so this runs about twice.
/// A rejection no declaration owns is the error.
fn core_checks_covered(
    decls: &mut [(String, Covered)],
    supers: &std::collections::BTreeMap<String, Vec<String>>,
    pointer_width: u32,
) -> Result<(), String> {
    loop {
        let trees: Vec<_> = decls
            .iter()
            .filter_map(|(_, o)| o.as_ref().ok())
            .cloned()
            .collect();
        let st = &mut c::new_store();
        let env = Env::of(st, pointer_width, &trees);
        let (program, origins) = elaborate_program_with_origins(st, &env, &trees)
            .map_err(|e| format!("the covered declarations do not elaborate together: {e}"))?;
        let joined = program.after(c::prelude());
        // Every rejected body in one pass; a rejection outside a body ends
        // the pass at that declaration.
        let rejected =
            match c::check::check_program_each(st, &joined, Some(&crate::from_typed::FactSearch)) {
                Ok((_, failed)) if failed.is_empty() => return Ok(()),
                Ok((_, failed)) => failed,
                Err(e) => vec![e],
            };
        for e in rejected {
            let by_origin = origins.iter().find(|o| o.name == e.decl).and_then(|o| {
                decls.iter().position(|(_, d)| {
                    d.as_ref()
                        .is_ok_and(|d| d.file == o.file && d.node == o.decl)
                })
            });
            let by_path = || {
                decls.iter().position(|(k, d)| {
                    d.is_ok()
                        && ["fn ", "type ", "trait ", "prop ", "perm "]
                            .iter()
                            .any(|p| k.strip_prefix(p) == Some(e.decl.as_str()))
                })
            };
            let Some(i) = by_origin.or_else(by_path) else {
                return Err(format!("the chapter 13 checker rejects them: {e}"));
            };
            decls[i].1 = Err(("the chapter 13 checker", e.detail.clone()));
        }
        uses_only_covered(decls, supers);
    }
}

/// For each implementation, by its key, the implementations of its trait's
/// supertraits for the same type that the standard library declares, by
/// theirs: Core checks an implementation only with them
/// (`core.check.trait`). Types are told apart by their head: the
/// declaration a struct or enum type names, or the type itself.
fn supertrait_impls<E>(
    named: &[(u32, String, Result<proverb_typed::TypedDecl, E>)],
) -> std::collections::BTreeMap<String, Vec<String>> {
    use proverb_typed as t;
    let mut traits: std::collections::BTreeMap<String, Vec<String>> = Default::default();
    let mut impls: Vec<(String, String, String)> = vec![];
    for (_, key, tree) in named {
        let Ok(d) = tree else { continue };
        match &d.kind {
            t::DeclKind::Trait(tr) => {
                traits.insert(
                    d.path_of(d.path).to_string(),
                    tr.supertraits
                        .iter()
                        .map(|s| d.path_of(s.r#trait).to_string())
                        .collect(),
                );
            }
            t::DeclKind::Impl(i) => {
                let Some(tr) = &i.r#trait else { continue };
                let head = match d.ty(i.self_ty) {
                    t::Ty::Adt { path, .. } => d.path_of(*path).to_string(),
                    other => format!("{other:?}"),
                };
                impls.push((key.clone(), d.path_of(tr.r#trait).to_string(), head));
            }
            _ => {}
        }
    }
    impls
        .iter()
        .map(|(key, tr, head)| {
            let needed = traits.get(tr).map_or(&[][..], |v| &v[..]);
            let by = impls
                .iter()
                .filter(|(_, s, h)| h == head && needed.contains(s))
                .map(|(k, _, _)| k.clone())
                .collect();
            (key.clone(), by)
        })
        .collect()
}

/// A declaration's typed tree, or why it is not covered.
pub type Covered = Result<proverb_typed::TypedDecl, (&'static str, String)>;

/// The standard library reaches the core as one program, so a declaration
/// is covered only when everything it uses is: an implementation whose
/// member stops, or a function that calls one that stops, stops too, with
/// the first such use as why. Uses are the paths a typed tree names.
/// Functions, types and traits are what a use can name; an inherent
/// implementation is not a declaration of the core, and shares its type's
/// path.
fn uses_only_covered(
    decls: &mut [(String, Covered)],
    supers: &std::collections::BTreeMap<String, Vec<String>>,
) {
    // What a key's declaration is named by where it is used: a trait
    // implementation (`impl#n`) by the calls its members answer; an
    // inherent one is keyed by its type, which other uses name, so not
    // that.
    let target = |key: &str| {
        ["fn ", "type ", "trait ", "prop ", "perm "]
            .iter()
            .find_map(|k| key.strip_prefix(k))
            .or_else(|| {
                key.strip_prefix("impl ").filter(|p| {
                    p.rsplit("::")
                        .next()
                        .is_some_and(|l| l.starts_with("impl#"))
                })
            })
            .map(str::to_string)
    };
    let mut stopped: std::collections::BTreeSet<String> = decls
        .iter()
        .filter(|(_, o)| o.is_err())
        .filter_map(|(k, _)| target(k))
        .collect();
    let mut stopped_impls: std::collections::BTreeSet<String> = decls
        .iter()
        .filter(|(k, o)| o.is_err() && k.starts_with("impl "))
        .map(|(k, _)| k.clone())
        .collect();
    loop {
        let mut changed = false;
        for (key, outcome) in decls.iter_mut() {
            let Ok(d) = outcome else { continue };
            let own = d.paths.get(d.path.0 as usize).cloned();
            let used = d
                .paths
                .iter()
                // `ModelOf<T>` names the built-in `Model` trait, whose
                // projection elaboration reads itself (`core.check.trait`)
                .filter(|p| p.as_str() != crate::from_typed::MODEL)
                .find(|p| Some(*p) != own.as_ref() && stopped.contains(*p))
                .cloned();
            let needed = supers
                .get(key.as_str())
                .and_then(|by| by.iter().find(|k| stopped_impls.contains(*k)));
            let why = match (used, needed) {
                (Some(used), _) => format!("it uses `{used}`, which is not covered"),
                (None, Some(k)) => format!(
                    "it needs `{}`, its type's implementation of a supertrait, which is not covered",
                    k.trim_start_matches("impl ")
                ),
                (None, None) => continue,
            };
            *outcome = Err(("uses", why));
            if let Some(t) = target(key) {
                stopped.insert(t);
            }
            if key.starts_with("impl ") {
                stopped_impls.insert(key.clone());
            }
            changed = true;
        }
        if !changed {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_single_surviving_arm_keeps_its_guard() {
        for (body, valid) in [
            ("if d == 0 { return 0; } n / d", true),
            ("if d != 0 { } else { return 0; } n / d", true),
            (
                "if d == 0 { return 0; } if n == 0 { return 0; } (d / n) / d",
                true,
            ),
            (
                "let mut x = n; if d == 0 { return 0; } else { x = 1; } x / d",
                true,
            ),
            ("let mut x = d; if x == 0 { x = 1; return 0; } n / x", true),
            (
                "let mut x = d; if x == 0 { return 0; } else { x = 0; } n / x",
                false,
            ),
            ("if d == 0 { } n / d", false),
            ("if d != 0 { return 0; } n / d", false),
            ("let mut x = d; if x == 0 { return 0; } x = 0; n / x", false),
        ] {
            let text = format!("fn divide(n: u32, d: u32) -> u32 {{ {body} }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect(&text);
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).expect(&text);
            let mut program = p.after(c::prelude());
            let verified = crate::from_typed::fill_holes(st, &mut program);
            if valid {
                assert!(verified.is_ok(), "{text}: {verified:?}");
            } else {
                assert_eq!(
                    verified.unwrap_err().rule,
                    c::error::Rule::ElabHole,
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn locate_only_the_failed_certificate_in_a_rejected_definition() {
        // Both definitions are rejected. In the second, the computation
        // succeeds but proves a proposition other than the declared one.
        for (rhs, blame) in [(3, true), (2, false)] {
            let text = format!("logic fn bad() -> @(2 === 3) {{ prove!(2 === {rhs}) by compute }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect(&text);
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, origins) = elaborate_program_with_origins(st, &env, &own).expect(&text);
            let mut program = p.after(c::prelude());
            let error = crate::from_typed::fill_holes(st, &mut program).unwrap_err();
            assert_eq!(error.rule, c::error::Rule::SyntaxDecls);
            let origin = origins.iter().find(|f| f.name == error.decl).unwrap();
            assert_eq!(origin.failed_computation().is_some(), blame);
            let (diagnostic, _) = origin.rejected_proof().expect("a rejected proof result");
            assert_eq!(diagnostic.code, 312);
            assert_eq!(
                diagnostic.message.render("goal").contains("by compute"),
                blame
            );
        }
    }

    #[test]
    fn named_procedures_do_not_fall_back_to_general_search() {
        for (text, valid) in [
            ("fn same(x: u32) { prove!(x == x) by compute; }", true),
            (
                "fn inc(x: u32) needs(@(x < 10)) { prove!(x + 1 <= 10) by linear; }",
                true,
            ),
            (
                "fn add(x: u32) -> u32 needs(@(x < 10)) { x + 1 by linear }",
                true,
            ),
            (
                "fn add(x: u32) -> u32 needs(@(x < 10)) { x + 1 by compute }",
                false,
            ),
            (
                "fn third(xs: [u32; 4], i: usize, h: @(i < 4)) -> u32 { xs[i] by h }",
                true,
            ),
            (
                "fn wrong(xs: [u32; 4], i: usize, h: @(i < 4), bad: @(i < 5)) -> u32 { xs[i] by bad }",
                false,
            ),
            (
                "fn third(xs: [u32; 4], i: usize, h: @(i < 3)) -> u32 { xs[i] by linear }",
                true,
            ),
            (
                "fn set(xs: &mut [u32], i: usize, h: @(i < xs.len())) { (xs[i] by h) = 0; }",
                true,
            ),
            (
                "fn last_index(xs: &[u32], h: @(1 <= xs.len())) -> usize { xs.len() - 1 by h }",
                true,
            ),
            ("fn constant() -> u32 { 1u32 + 2u32 by compute }", true),
            ("fn low(x: u32, h: @(x < 256)) -> u8 { x as u8 by h }", true),
            (
                "fn low(x: u32, h: @(x < 256), bad: @(x < 257)) -> u8 { x as u8 by bad }",
                false,
            ),
            (
                "fn low(x: u32) -> u8 needs(@(x < 252)) { x as u8 by linear }",
                true,
            ),
            (
                "fn mid(lo: u32, hi: u32) -> u32 needs(@(lo <= hi)) { lo + (hi - lo) / 2 by linear }",
                true,
            ),
            ("fn reflexive(b: bool) { prove!(b === b); }", true),
            (
                "fn reflexive(b: bool) { prove!(b === b) by linear; }",
                false,
            ),
            (
                "logic fn inc(n: Nat, h: @(n < 10)) -> @(n + 1 <= 10) { prove!(n + 1 <= 10) by linear }",
                true,
            ),
            ("fn le(x: u32) { prove!(x <= x) by compute; }", true),
            (
                "fn pair(x: u32) { prove!(x == x && 2 < 3) by compute; }",
                true,
            ),
            ("fn sum() { prove!(1 + 2 === 3) by compute; }", true),
            ("fn wrong() { prove!(1 + 2 === 4) by compute; }", false),
            ("fn wrong() { prove!(false) by compute; }", false),
            (
                "logic fn named(n: Nat) -> @(n === n) { prove!(n === n) by compute }",
                true,
            ),
            (
                "logic fn different(n: Nat, m: Nat, h: @(n === m)) -> @(n === m) { prove!(n === m) by compute }",
                false,
            ),
            (
                "fn from_fact(x: u32, y: u32) needs(@(x === y)) { prove!(x === y); }",
                true,
            ),
            (
                "fn from_fact(x: u32, y: u32) needs(@(x === y)) { prove!(x === y) by compute; }",
                false,
            ),
            (
                "logic fn hidden(n: Nat) -> Prop { n === n } logic fn use_it(n: Nat) -> @(hidden(n)) { prove!(hidden(n)) by compute }",
                false,
            ),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect(text);
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let result = elaborate_program_with_origins(st, &env, &own);
            match result {
                Ok((p, _)) => {
                    let mut program = p.after(c::prelude());
                    let verified = crate::from_typed::fill_holes(st, &mut program);
                    assert_eq!(verified.is_ok(), valid, "{text}: {verified:?}");
                }
                Err(e) => {
                    assert!(!valid, "{text}: {e:?}");
                    assert_eq!(
                        e.diagnostic.as_ref().map(|d| d.code),
                        Some(312),
                        "{text}: {e:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_static_keeps_its_place_and_the_initializer_is_checked() {
        for (text, valid) in [
            ("fn get() -> u32 { ANSWER }", true),
            ("fn get() -> u32 { VALUE }", true),
            (
                "fn read(x: &u32) -> u32 { x } fn get() -> u32 { read(&ANSWER) }",
                true,
            ),
            ("fn write() { ANSWER = 0u32; }", false),
        ] {
            let text = format!("const VALUE: u32 = 42u32; static ANSWER: u32 = VALUE; {text}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            if checked.errors() > 0 {
                assert!(!valid, "{text}");
                continue;
            }
            assert!(typed_out::declaration_errors(&resolved, &checked).is_empty());
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            assert_eq!(p.statics.len(), 1);
            let mut p = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut p);
            assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
        }
    }

    #[test]
    fn retained_declarations_match_clean_elaboration_in_source_order() {
        use crate::from_typed::ElaborationCache;
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let mut run = |st: &mut Store, values: [u32; 5], reverse: bool, width, misses, pulled| {
            let text = values
                .iter()
                .enumerate()
                .map(|(i, v)| format!("fn item{i}() -> u32 {{ {v}u32 }}\n"))
                .collect::<String>();
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let mut own = own_trees(&resolved, &checked).unwrap();
            assert_eq!(own.len(), 5);
            if reverse {
                own.reverse();
            }
            let env = Env::empty(width).source(&own).with(st, &own);
            let depth = st.lineage().len();
            let ids = &checked.sigs.identities;
            let last = own.last().unwrap();
            let key = ids
                .of(proverb_resolve::FileId(last.file), last.node.0)
                .unwrap();
            let requests = proverb_work::Requests::default();
            let _ticket = requests.request(key, proverb_work::Priority::Blocking);
            let actual = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                proverb_work::Schedule {
                    threads: 3,
                    requests: Some(&requests),
                },
                Some(ids),
                Some((&mut cache).into()),
            )
            .unwrap();
            assert_eq!(cache.counts(), (own.len() - misses, misses));
            assert_eq!(actual.1.last().unwrap().identity, Some(key));
            assert_eq!(requests.dispatched(), pulled);
            if misses == 0 {
                assert_eq!(st.lineage().len(), depth);
            }
            // The single-threaded control has no requests and no cache,
            // but must receive the same source identities and term arena.
            // Compare both the program and every published origin.
            let clean = after_with_workers(st, &env, &own, c::prelude(), 1.into(), Some(ids), None)
                .unwrap();
            assert_eq!(actual, clean);
        };
        run(&mut st, [1; 5], false, 64, 5, 1);
        run(&mut st, [1; 5], true, 64, 0, 0);
        run(&mut st, [2, 1, 2, 1, 2], false, 64, 3, 1);
        run(&mut st, [2; 5], false, 64, 2, 0);
        run(&mut st, [2; 5], false, 32, 5, 1);
        run(&mut st, [2; 5], false, 32, 0, 0);
        run(&mut c::new_store(), [2; 5], false, 32, 5, 1);
    }

    #[test]
    fn changed_contracts_refresh_only_readers_of_each_input() {
        use crate::from_typed::FactSearch;
        let mut cache = crate::from_typed::ElaborationCache::default();
        let st = &mut c::new_store();
        let mut checker = c::check::FillingSession::new(FactSearch, None);
        for (revision, (post, bound, misses)) in [
            ("", 10, 4),
            ("gives(@(r === n))", 10, 2),
            // Same binder count, only the leaf needs new lowering.
            ("gives(@(r === r))", 10, 1),
            ("gives(@(r === r))", 10, 0),
            ("", 10, 2),
            // Wrong proof, repeat the invalid revision, then revert.
            ("", 11, 2),
            ("", 11, 0),
            ("", 10, 2),
        ]
        .into_iter()
        .enumerate()
        {
            let text = format!(
                "fn root(n: u32, h: @(n < 10)) -> u32 {{ caller(n, h) }}
                 fn caller(n: u32, h: @(n < 10)) -> u32 {{ leaf(n, h) }}
                 fn independent(n: u32) -> u32 {{ n }}
                 fn leaf(n: u32, _h: @(n < {bound})) -> (r: u32) {post} {{ n }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 3);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let ids = Some(checked.sigs.identities.as_ref());
            let live = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                3.into(),
                ids,
                Some((&mut cache).into()),
            )
            .unwrap();
            let fresh =
                after_with_workers(st, &env, &own, c::prelude(), 1.into(), ids, None).unwrap();
            assert_eq!(live, fresh);
            assert_eq!(cache.counts(), (4 - misses, misses), "{post}");
            let (mut program, mut control) = (live.0, fresh.0);
            let expected = c::check::check_and_fill(st, &mut control, &FactSearch, None, 1);
            assert_eq!(expected.is_ok(), bound == 10, "{text}: {expected:?}");
            let result = checker.check_and_fill(st, &mut program, 3);
            assert_eq!(result.as_ref().err(), expected.as_ref().err(), "{text}");
            // A different guarantee with the same binder count can reuse
            // raw lowering, but the direct caller needs a fresh judgment.
            if let Ok(reused) = result {
                let total = program.bodies.len() + program.erased_fns.len();
                match revision {
                    0 => assert_eq!(reused, 0),
                    1 | 2 | 4 => {
                        assert_eq!(reused, total - 2);
                        assert!(checker.changes().is_none());
                    }
                    3 | 7 => assert_eq!(reused, total),
                    _ => unreachable!(),
                }
            }
            assert_eq!(program, control);
        }
    }

    #[test]
    fn logical_body_edits_refresh_only_the_definition_and_explicit_openers() {
        use crate::from_typed::FactSearch;
        let mut checker = c::check::FillingSession::new(FactSearch, None);
        let mut cache = crate::from_typed::ElaborationCache::default();
        let st = &mut c::new_store();
        for (bound, open, workers, misses, retain_checks) in [
            (10, true, 1, 4, false),
            (11, true, 3, 2, false),
            (11, true, 1, 0, true),
            (10, true, 2, 2, false),
            // Dropping the last opener removes the generated equation.
            // The subsequent body edit changes only an opaque value.
            (10, false, 2, 2, false),
            (11, false, 3, 1, true),
            (11, true, 1, 2, false),
        ] {
            let opening = if open {
                "let _k: @(unfold!(p(n))) = h;"
            } else {
                ""
            };
            let text = format!(
                "
                logic fn p(n: Nat) -> Prop {{ n < {bound} }}
                fn use_name(n: u32) -> u32 needs(@(p(n))) {{ n }}
                fn other(n: u32) -> u32 {{ n }}
                fn use_body(n: u32) -> u32 needs(h: @(p(n))) {{
                    {opening} n
                }}
            "
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, workers);
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let ids = Some(checked.sigs.identities.as_ref());
            let live = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                workers.into(),
                ids,
                Some((&mut cache).into()),
            )
            .unwrap();
            let fresh =
                after_with_workers(st, &env, &own, c::prelude(), 1.into(), ids, None).unwrap();
            assert_eq!(live, fresh);
            let (mut p, mut control) = (live.0, fresh.0);
            c::check::check_and_fill(st, &mut control, &FactSearch, None, 1).unwrap();
            let reused = checker.check_and_fill(st, &mut p, workers).unwrap();
            assert_eq!(p, control);
            let all = p.bodies.len() + p.erased_fns.len();
            assert_eq!(reused, if retain_checks { all } else { 0 });
            assert_eq!(cache.counts(), (4 - misses, misses));
        }
    }

    #[test]
    fn only_named_bodies_get_equations_and_only_written_sites_use_them() {
        use proverb_core::proof_kernel::unfold::equation_name;
        let source = "
            logic fn closed(n: Nat) -> Nat { n + 1 }
            logic fn p(n: Nat) -> Prop { n < 10 }
            logic fn open(n: Nat, h: @(p(n))) -> @(n < 10) {
                let k: @(unfold!(p(n))) = h;
                k
            }
        ";
        for extra in [
            "",
            "logic fn implicit(n: Nat, h: @(p(n))) -> @(n < 10) { h }",
        ] {
            let text = format!("{source}{extra}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).expect("elaboration");
            let closed = p
                .definitions
                .iter()
                .find(|d| d.name == "example::closed")
                .unwrap();
            assert!(closed.opaque_body);
            assert!(
                !p.definitions
                    .iter()
                    .any(|d| d.name == equation_name(&closed.name))
            );
            assert!(
                p.definitions
                    .iter()
                    .any(|d| d.name == equation_name("example::p"))
            );
            let mut program = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut program);
            if extra.is_empty() {
                result.unwrap();
            } else {
                assert_eq!(result.unwrap_err().decl, "example::implicit");
            }
        }
    }

    #[test]
    fn comparison_operands_live_until_the_last_link() {
        use crate::from_typed::FactSearch;
        let text = "
            fn inside(lo: u32, i: u32, n: u32) -> bool needs(@(i < 100)) {
                lo <= (i + 1 by linear) < n
            }
            fn id(x: u32) -> u32 { x }
            fn nested(a: u32, b: u32) -> bool { 0 <= id(a) < id(b) <= 100 }";
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).unwrap();
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
        c::check::check_and_fill(st, &mut p.after(c::prelude()), &FactSearch, None, 1).unwrap();
    }

    #[test]
    fn compound_assignment_checks_its_procedure_separately_from_the_rhs() {
        use crate::from_typed::FactSearch;
        for (rhs, outer, valid) in [
            ("linear", "linear", true),
            ("compute", "linear", false),
            ("linear", "compute", false),
        ] {
            let text = format!(
                "fn bump(n: u32) -> u32 needs(@(n < 10)) {{
                let mut x = n;
                x += (n + 1 by {rhs}) by {outer};
                x
            }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let result =
                c::check::check_and_fill(st, &mut p.after(c::prelude()), &FactSearch, None, 1);
            assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
        }
    }

    #[test]
    fn live_search_tracks_procedure_changes_on_the_same_obligation() {
        use crate::from_typed::FactSearch;
        let st = &mut c::new_store();
        let mut live = c::check::FillingSession::new(FactSearch, None);
        for (by, valid) in [
            ("", true),
            (" by linear", true),
            (" by compute", false),
            (" by linear", true),
        ] {
            let text = format!("fn add(x: u32) -> u32 needs(@(x < 10)) {{ x + 1{by} }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let mut candidate = p.after(c::prelude());
            let mut clean = candidate.clone();
            let fresh = c::check::check_and_fill(st, &mut clean, &FactSearch, None, 1);
            assert_eq!(fresh.is_ok(), valid, "{text}: {fresh:?}");
            let result = live.check_and_fill(st, &mut candidate, 2);
            assert_eq!(result.as_ref().err(), fresh.as_ref().err(), "{text}");
            assert_eq!(candidate, clean, "{text}");
        }
    }

    #[test]
    fn live_search_tracks_the_called_contract_across_source_edits() {
        use crate::from_typed::FactSearch;
        let st = &mut c::new_store();
        let mut live = c::check::FillingSession::new(FactSearch, None);
        let mut total = 0;
        // The caller stays byte-for-byte unchanged on the bad edit.
        for (i, (needs, arg, leaf)) in [
            (true, true, true),
            (true, true, false),
            (false, true, false),
            (true, true, false),
            (false, false, false),
        ]
        .into_iter()
        .enumerate()
        {
            let text = format!(
                "fn require(x: bool) needs(@(x === {needs})) {{}}
                 fn call() {{ require({arg}); }}
                 fn unrelated() -> bool {{ {leaf} }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let mut p = p.after(c::prelude());
            let mut control = p.clone();
            let fresh = c::check::check_and_fill(st, &mut control, &FactSearch, None, 1);
            assert_eq!(fresh.is_err(), i == 2);
            if fresh.is_ok() {
                assert_ne!(control, p, "expected an actual proof hole");
            }
            let result = live.check_and_fill(st, &mut p, 2);
            assert_eq!(result.as_ref().err(), fresh.as_ref().err());
            assert_eq!(p, control);
            match i {
                0 => {
                    assert_eq!(result.unwrap(), 0);
                    total = p.bodies.len() + p.erased_fns.len();
                }
                1 => assert_eq!(result.unwrap(), total - 1),
                2 => assert_eq!(result.unwrap_err().rule, c::error::Rule::ElabHole),
                3 => assert_eq!(result.unwrap(), total),
                4 => {
                    assert_eq!(result.unwrap(), total - 2);
                    assert!(
                        live.changes().is_none(),
                        "signature edit must invalidate erasure"
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn contract_proofs_keep_their_function_across_unrelated_declarations() {
        for (n, valid) in [(2, true), (0, false)] {
            let source = format!(
                "logic fn pred(n: Nat) -> Nat needs(@(1 <= n)) {{ n }}
                 fn before() {{}}
                 fn first() needs(@(unfold!(pred(1)) === 1)) {{}}
                 fn between() {{}}
                 fn second() needs(@(unfold!(pred({n})) === {n})) {{}}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let result = elaborate_program_with_origins(st, &env, &own);
            if valid {
                let (program, _) = result.unwrap();
                c::check::check_program(st, &program.after(c::prelude())).unwrap();
            } else {
                assert_eq!(result.unwrap_err().diagnostic.unwrap().code, 312);
            }
        }
    }

    #[test]
    fn an_unused_proof_binder_still_requires_evidence_at_an_opening() {
        for code in [
            "fn bad(x: u32) needs(@(unfold!(pred(x)) <= x)) {}",
            "fn bad() { prove!(unfold!(pred(0)) === 0); }",
        ] {
            let source = format!("logic fn pred(n: Nat) -> Nat needs(@(1 <= n)) {{ n }} {code}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            match elaborate_program_with_origins(st, &env, &own) {
                Err(e) => assert_eq!(e.diagnostic.unwrap().code, 312),
                Ok((p, _)) => {
                    let mut p = p.after(c::prelude());
                    let err = crate::from_typed::fill_holes(st, &mut p).unwrap_err();
                    assert_eq!(err.rule, c::error::Rule::ElabHole);
                }
            }
        }
    }

    #[test]
    fn model_lookup_uses_the_type_namespace_in_either_order() {
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(
            "fn value() -> u32 { 1u32 }",
        ));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let mut decls = std_trees(&resolved, &checked).unwrap();
        let mut st = c::new_store();
        let baseline = Env::of(&mut st, 64, &decls);
        let (path, model) = baseline.own_models.iter().next().expect("std Ref model");
        // Exercise the typed boundary independently of the surface
        // syntax and the current order chosen by typed export.
        let mut function = own_trees(&resolved, &checked).unwrap().pop().unwrap();
        function.paths[function.path.0 as usize] = path.clone();
        decls.push(function);
        assert_eq!(
            Env::of(&mut st, 64, &decls).own_models.get(path),
            Some(model)
        );
        decls.rotate_right(1);
        assert_eq!(
            Env::of(&mut st, 64, &decls).own_models.get(path),
            Some(model)
        );
    }

    /// A library's view extended with a program's declarations is the view
    /// of both together.
    #[test]
    fn the_library_view_extended_is_the_whole_view() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
        for name in [
            "size-int-impls.prvb",
            "where-bound-call.prvb",
            "where-bounds.prvb",
            "member-models.prvb",
        ] {
            let text = std::fs::read_to_string(format!("{dir}{name}")).expect("the program reads");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let std = std_trees(&resolved, &checked).expect("typed trees");
            let all: Vec<_> = std.iter().chain(&own).cloned().collect();
            let st = &mut c::new_store();
            let extended = Env::of(st, 64, &std).with(st, &own);
            assert!(
                extended == Env::of(st, 64, &all),
                "{name}: the extended view differs"
            );
        }
    }
}
