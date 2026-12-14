//! A checked source package taken to one chapter 13 program: the typed trees
//! of the package and of the standard library, then elaboration of the whole
//! program. The driver's chapter 13 path and `cargo xtask pipeline` both
//! start here.

use proverb_core::chapter13 as c;
use proverb_resolve::Resolved;
use proverb_store::terms::Store;
use proverb_types::typed_out;

use crate::from_typed::{
    Env, FnOrigins, elaborate, elaborate_program_after, elaborate_program_with_origins,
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
    let mut decls = vec![];
    for (_, tree) in typed_out::emit_all(resolved, checked) {
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => {
                return Err(Stop {
                    stage: "typed trees",
                    why: why.what,
                    diagnostic: None,
                    internal: false,
                });
            }
        }
    }
    // The list is the standard library's check, made once by its test
    // (`std_declarations`); a build takes it as given and elaborates the
    // standard library only as part of the program.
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
    let env = Env::of(st, pointer_width, &decls);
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
    let mut own = vec![];
    for (_, tree) in typed_out::emit_all(resolved, checked) {
        own.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            why: why.what,
            diagnostic: None,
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

/// What elaboration knows of the standard library's covered declarations,
/// built once with the library ([`std_library`]): a build extends it
/// with its own declarations ([`Env::with`]) instead of building it again.
/// Its terms are in `st`, the store a build's program shares.
pub fn std_env(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<Env, String> {
    let std = std_trees(resolved, checked).map_err(|s| s.why)?;
    Ok(Env::of(st, pointer_width, &std))
}

fn elaboration_stop(e: crate::from_typed::Unsupported) -> Stop {
    Stop {
        stage: "elaboration",
        why: e.to_string(),
        diagnostic: e.diagnostic.map(|d| (d, e.node)),
        internal: e.internal,
    }
}

/// The standard library's covered declarations as one checked program,
/// after the prelude, every proof the checker found written in: what the
/// compiler is built with, so that no build checks it again
/// (`core.syntax.decls`). An error is a rejection that no one declaration
/// owns, as for [`std_declarations`].
pub fn std_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<c::Program, String> {
    let std = std_trees(resolved, checked).map_err(|s| s.why)?;
    let env = Env::of(st, pointer_width, &std);
    let (program, _) = elaborate_program_with_origins(st, &env, &std)
        .map_err(|e| format!("the standard library does not elaborate: {e}"))?;
    let program = program.after(c::prelude());
    let fills = c::check::check_program_with(st, &program, Some(&crate::from_typed::FactSearch))
        .map_err(|e| format!("the standard library does not check: {e}"))?;
    Ok(program.filled(st, &fills))
}

/// [`chapter13_program`] against `library`, the standard library as
/// [`std_library`] made it, and `std_env`, its view as [`std_env`] made
/// it: only the program's own declarations are elaborated, and they
/// follow the library. Check the result with
/// [`c::check::check_program_over`], with the library's admitted environment.
pub fn chapter13_program_after(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let own = own_trees(resolved, checked)?;
    let env = std_env.clone().with(st, &own);
    elaborate_program_after(st, &env, &own, library).map_err(elaboration_stop)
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
    fn memory_indices_keep_the_pointer_cell_and_address() {
        use proverb_resolve::PackageSource;
        // Isolate the index rule from the ledger. The test record
        // grants no access to memory and has no trusted constructor.
        let storage = r#"
#[derive(!Discard)]
pub perm UninitCells<T: ?Discard>(id: CellId, a: Addr) { state: Nat }
"#;
        let source = r#"use std::mem::{Addr, UninitCells as Right};
logic fn transfer(p: Ptr<()>, _q: Ptr<()>, _a: Addr, s: Right<()>(p.addr)) -> Right<()>(p.addr) { s }
"#;
        let runtime = format!(
            "{source}{}",
            r#"
logic fn view(p: Ptr<()>, r: &Right<()>(p.addr)) {}
fn inspect(p: Ptr<()>, _q: Ptr<()>, r: &Right<()>(p.addr), flag: bool) {
    if flag { view(p, &r); }
    view(p, &r);
}
"#
        );
        let mutable = runtime.replace("fn inspect(p: Ptr", "fn inspect(p: &mut Ptr");
        for (program, expected) in [
            (runtime.clone(), "ok"),
            (mutable.clone(), "ok"),
            (
                mutable.replace("if flag { view", "if flag { p = _q; view"),
                "other",
            ),
            (runtime.replace("view(p, &r)", "view(_q, &r)"), "other"),
            (source.to_owned(), "ok"),
            (
                source
                    .replace("Addr, UninitCells", "Addr, CellId, UninitCells")
                    .replace("_a: Addr", "id: CellId, _a: Addr")
                    .replace("Right<()>(p.addr)", "Right<()>(id, p.addr)"),
                "long",
            ),
            (
                source
                    .replace(
                        "logic fn transfer",
                        "#[derive(Logical, Copy)]\nstruct View { addr: Addr }\nlogic fn transfer",
                    )
                    .replace("_a: Addr", "v: View")
                    .replace("-> Right<()>(p.addr)", "-> Right<()>(v.addr)"),
                "address",
            ),
            (
                source.replace("-> Right<()>(p.addr)", "-> Right<()>(_q.addr)"),
                "other",
            ),
            (
                source.replace("-> Right<()>(p.addr)", "-> Right<()>(_a)"),
                "address",
            ),
        ] {
            let mut packages = proverb_resolve::with_std(PackageSource::from_example(&program));
            let mem = packages
                .iter_mut()
                .find(|p| p.standard)
                .unwrap()
                .files
                .iter_mut()
                .find(|(_, t)| t.contains("pub struct CellId "))
                .unwrap();
            mem.1.push_str(storage);
            let resolved = proverb_resolve::resolve(packages);
            let checked = proverb_types::check_with_locals(&resolved, 1);
            for (file, info) in resolved.world.files.iter().zip(&checked.files) {
                if !resolved.world.in_std(file.module) {
                    assert!(info.diags.is_empty(), "{program}: {:?}", info.diags);
                }
            }
            let mut own = own_trees(&resolved, &checked).unwrap();
            let std = std_trees(&resolved, &checked).unwrap();
            let record = std
                .iter()
                .find(|t| t.path_of(t.path) == "std::mem::UninitCells")
                .expect("memory record");
            own.insert(0, record.clone());
            let st = &mut c::new_store();
            let env = Env::of(st, 64, &std).with(st, &own);
            let elaborated = elaborate_program_with_origins(st, &env, &own);
            if expected == "address" {
                let Err(e) = elaborated else {
                    panic!("bare address accepted")
                };
                let diagnostic = e.diagnostic.expect("missing cell");
                assert_eq!(diagnostic.code, 224);
                assert!(diagnostic.message.contains("address alone"));
                continue;
            }
            let (p, _) = elaborated.expect("elaboration");
            let (_, sig) = p
                .fns
                .iter()
                .find(|(name, _)| name.ends_with("::transfer"))
                .expect("transfer");
            assert!(sig.erased && !sig.needs.is_empty(), "{sig:?}");
            let c::LogicalTy::Perm { indices, .. } = &sig.needs[0].ty else {
                panic!("no permission")
            };
            assert_eq!(indices.len(), 4);
            let implicit = if expected == "long" {
                assert!(matches!(c::tree::tree(st, indices[2]), c::TmTree::Var { x } if x == "id"));
                1
            } else {
                0
            };
            for (&index, head) in indices[2..]
                .iter()
                .zip(["Ptr.cell", "Ptr.addr"])
                .skip(implicit)
            {
                let c::TmTree::App { f, a } = c::tree::tree(st, index) else {
                    panic!("pointer observation")
                };
                assert!(matches!(*a, c::TmTree::Var {x} if x == "p"));
                let c::TmTree::App { f, .. } = *f else {
                    panic!("target argument")
                };
                assert!(matches!(*f, c::TmTree::Const {name, ..} if name == head));
            }
            let mut program = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut program);
            match expected {
                "ok" | "long" => result.unwrap(),
                _ => assert_eq!(result.unwrap_err().rule, c::error::Rule::CheckCall),
            }
        }
        let local = format!(
            "use std::mem::{{CellId, Addr}};\n{storage}\nlogic fn local(p: Ptr<()>, s: UninitCells<()>(p.addr)) {{}}"
        );
        let r = proverb_resolve::resolve(PackageSource::from_example(&local));
        let checked = proverb_types::check_with_locals(&r, 1);
        assert!(checked.files.iter().flat_map(|f| &f.diags).any(|d| {
            d.code.0 == 201 && d.message.contains("logical indices for `UninitCells`")
        }));
    }

    #[test]
    fn borrowed_permission_snapshot_equality_preserves_the_operand() {
        let source = r#"
#[derive(!Discard)]
perm Seat(row: Nat) { held: Nat }
logic fn same<row: Nat>(a: &Seat(row), b: &Seat(row), h: @(snap!(a) === snap!(a)))
    -> @(snap!(a) === snap!(b)) { h }
"#;
        let generic = source
            .replace("Seat(row: Nat)", "Seat<T: ?Discard>(row: Nat)")
            .replace("held: Nat", "held: Snap<T>, count: Nat")
            .replace("same<row", "same<T: ?Discard, row")
            .replace("Seat(row)", "Seat<T>(row)");
        let valid = |s: &str| s.replace("h: @(snap!(a) === snap!(a)", "h: @(snap!(a) === snap!(b)");
        for (program, expected) in [
            (source.to_owned(), false),
            (valid(source), true),
            (valid(source).replace("{ h }", "{ _ }"), true),
            (valid(&generic), true),
            (generic, false),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&program));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::of(st, 64, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own)
                .expect("snapshot equality elaborates");
            let mut p = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut p);
            if expected {
                result.expect("explicit evidence");
                c::check::check_program(st, &p).expect("Core checks the proof");
            } else {
                assert_eq!(result.unwrap_err().rule, c::error::Rule::CheckJoin);
            }
        }
    }

    #[test]
    fn agreement_impl_checks_the_borrowed_values() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { held: Nat }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
"#;
        let proof_only = source.replace("held: Nat", "fixed: @(true)");
        let generic = source
            .replace("Seat(row: Nat)", "Seat<T: ?Discard>(row: Nat)")
            .replace("Seat(row)", "Seat<T>(row)")
            .replace("impl<row", "impl<T: ?Discard, row")
            .replace("held: Nat", "state: Snap<T>");
        let nested = source
            .replace(
                "perm Seat",
                "perm State(id: Nat) { value: Nat }\n#[derive(!Discard)]\nperm Seat",
            )
            .replace("held: Nat", "inner: State(row)");
        for (program, expected) in [
            (source.to_owned(), "unproved"),
            (proof_only.clone(), "checked"),
            (generic, "unproved"),
            (nested, "unproved"),
            (proof_only.replace("snap!(b)", "snap!(a)"), "wrong law"),
            (
                proof_only.replace("snap!(a) === snap!(b)", "true"),
                "wrong law",
            ),
            (proof_only.replace("&Self", "&Seat(0)"), "wrong law"),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&program));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(
                checked.errors(),
                0,
                "{program}\n{}",
                checked.render(&resolved)
            );
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::of(st, 64, &own);
            let lowered = elaborate_program_with_origins(st, &env, &own);
            if expected == "wrong law" {
                let Err(error) = lowered else {
                    panic!("wrong law accepted: {program}")
                };
                let diagnostic = error.diagnostic.expect("a mismatch in the law");
                assert_eq!(diagnostic.code, 312);
                assert!(diagnostic.help.contains("snap!(a) === snap!(b)"));
                continue;
            }
            let (p, _) = lowered.expect("permission step");
            assert!(
                p.fns
                    .iter()
                    .any(|(name, sig)| name.ends_with("::same") && sig.erased)
            );
            let mut p = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut p);
            if expected == "checked" {
                result.expect("there is no observable state");
                c::check::check_program(st, &p).expect("Core verifies the proof");
            } else {
                assert_eq!(
                    result.unwrap_err().rule,
                    c::error::Rule::ElabHole,
                    "{program}"
                );
            }
        }
    }

    #[test]
    fn implicit_record_needs_require_agreement_for_every_index() {
        let record = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
"#;
        let law = r#"
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
"#;
        let client = r#"
fn inspect<row: Nat>() needs(seat: &Seat(row)) {}
"#;
        let generic = format!("{record}{law}{client}")
            .replace("Seat(row: Nat)", "Seat<T: ?Discard>(row: Nat)")
            .replace("impl<row", "impl<T: ?Discard, row")
            .replace("for Seat(row)", "for Seat<T>(row)")
            .replace("&Seat(row)", "&Seat<u32>(row)");
        let diagonal = format!("{record}{law}{client}")
            .replace("Seat(row: Nat)", "Seat(row: Nat, column: Nat)")
            .replace("for Seat(row)", "for Seat(row, row)")
            .replace("&Seat(row)", "&Seat(row, 0)");
        for (source, expected) in [
            (format!("{record}{law}{client}"), true),
            (format!("{record}{client}"), false),
            (generic.clone(), true),
            (
                generic
                    .replace("impl<T: ?Discard, row", "impl<row")
                    .replace("for Seat<T>", "for Seat<u64>"),
                false,
            ),
            (diagonal, false),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::of(st, 64, &own);
            let lowered = elaborate_program_with_origins(st, &env, &own);
            if !expected {
                let Err(error) = lowered else {
                    panic!("missing law accepted")
                };
                assert_eq!(error.diagnostic.expect("agreement").code, 224);
                continue;
            }
            let (p, _) = lowered.expect("borrow a permission with a checked law");
            let mut p = p.after(c::prelude());
            crate::from_typed::fill_holes(st, &mut p).expect("proof of agreement");
            c::check::check_program(st, &p).expect("the explicit core permission checks");
        }
    }

    #[test]
    fn borrowed_permission_call_selects_exact_indices() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn inspect() needs(s: &Seat(1)) {}
fn relay() needs(first: &Seat(0), second: &Seat(1)) { inspect(); }
"#;
        let pointers = r#"
use std::perm::Fungible;
use std::mem::{Ptr, Addr};
#[derive(!Discard)]
perm Seat<T: ?Discard>(row: Addr) { fixed: @(true) }
impl<T: ?Discard, row: Addr> Fungible for Seat<T>(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn inspect<T: ?Discard>(p: Ptr<T>) needs(s: &Seat<T>(p.addr)) {}
fn relay(x: Ptr<u32>, y: Ptr<u32>) needs(first: &Seat<u32>(x.addr), second: &Seat<u32>(y.addr)) { inspect(x); }
"#;
        let erased = pointers.replace("fn inspect", "logic fn inspect");
        let exclusive = source
            .replace("inspect() needs", "inspect(r: &mut Seat(1)) needs")
            .replace(
                "relay() needs(first: &Seat(0), second: &Seat(1))",
                "relay(r: &mut Seat(1))",
            )
            .replace("inspect();", "inspect(&mut r);");
        let fraction = r#"
use std::perm::Fungible;
use std::mem::Frac;
#[derive(!Discard)]
perm Share(f: Frac) { fixed: @(true) }
impl<f: Frac> Fungible for Share(f) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn inspect<f: Frac>() needs(&Share(f)) {}
fn relay() needs(&Share(1)) { inspect<1>(); }
"#;
        for (program, expected) in [
            (
                source
                    .replace(
                        "inspect() needs(s: &Seat(1))",
                        "inspect<r: Nat>() needs(s: &Seat(r))",
                    )
                    .replace("inspect();", "inspect<1>();"),
                true,
            ),
            (
                source
                    .replace(
                        "inspect() needs(s: &Seat(1))",
                        "inspect<r: Nat>() needs(s: &Seat(r))",
                    )
                    .replace("inspect();", "inspect<2>();"),
                false,
            ),
            (fraction.to_owned(), true),
            (fraction.replace("inspect<1>", "inspect"), false),
            (
                fraction
                    .replace("&Share(1)", "&Share(Frac::half())")
                    .replace("inspect<1>", "inspect<{Frac::half()}>"),
                true,
            ),
            (fraction.replace("&Share(1)", "&Share(Frac::half())"), false),
            (
                fraction.replace(
                    "relay() needs(&Share(1)) { inspect<1>",
                    "relay<q: Frac>() needs(&Share(q)) { inspect<q>",
                ),
                true,
            ),
            (
                exclusive.replace(
                    "relay(r: &mut Seat(1))",
                    "relay(r: &mut Seat(1)) needs(&Seat(1))",
                ),
                true,
            ),
            (exclusive, false),
            (erased.clone(), true),
            (
                erased.replace("first: &Seat<u32>(x.addr)", "first: &Seat<u32>(y.addr)"),
                false,
            ),
            (pointers.to_owned(), true),
            (
                pointers.replace("first: &Seat<u32>(x.addr)", "first: &Seat<u32>(y.addr)"),
                false,
            ),
            (
                pointers.replace("first: &Seat<u32>(x.addr)", "first: &Seat<u64>(x.addr)"),
                false,
            ),
            (
                source.replace(
                    "() needs(first: &Seat(0), second: &Seat(1))",
                    "(seat: &Seat(1))",
                ),
                true,
            ),
            (
                source.replace(
                    "first: &Seat(0), second: &Seat(1)",
                    "&Seat(1), second: &Seat(1)",
                ),
                true,
            ),
            (source.to_owned(), true),
            (
                source.replace("second: &Seat(1)", "second: &Seat(2)"),
                false,
            ),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&program));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let mut own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let std = std_trees(&resolved, &checked).expect("std");
            let env = Env::of(st, 64, &std).with(st, &own);
            if program.contains("perm Share") {
                // Frac and its checked constructors are ordinary standard
                // declarations and do not belong to the Core prelude.
                own.splice(
                    ..0,
                    std.into_iter().filter(|d| {
                        let path = d.path_of(d.path);
                        path.starts_with("std::mem::")
                            && (path.ends_with("::Frac")
                                || path.ends_with("::whole_share")
                                || path.ends_with("::half"))
                    }),
                );
            }
            let lowered = elaborate_program_with_origins(st, &env, &own);
            if !expected {
                let Err(error) = lowered else {
                    panic!("wrong index accepted")
                };
                assert_eq!(error.diagnostic.expect("missing permission").code, 224);
                continue;
            }
            let (p, _) = lowered.expect("exact permission available");
            let mut p = p.after(c::prelude());
            crate::from_typed::fill_holes(st, &mut p).expect("agreement");
            c::check::check_program(st, &p).expect("the selected permission matches");
        }
    }

    fn check_record_call(program: &str, expected: bool) {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(program));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(
            checked.errors(),
            0,
            "{program}\n{}",
            checked.render(&resolved)
        );
        let own = own_trees(&resolved, &checked).expect("typed trees");
        let st = &mut c::new_store();
        let env = Env::of(st, 64, &own);
        let lowered = elaborate_program_with_origins(st, &env, &own);
        if !expected {
            let Err(error) = lowered else {
                panic!("invalid transfer accepted: {program}")
            };
            assert_eq!(error.diagnostic.expect("missing permission").code, 224);
            return;
        }
        let (p, _) = lowered.unwrap_or_else(|e| panic!("{program}\n{e:?}"));
        let mut p = p.after(c::prelude());
        crate::from_typed::fill_holes(st, &mut p).unwrap_or_else(|e| panic!("{program}\n{e:?}"));
        c::check::check_program(st, &p).expect("the selected permissions match");
    }

    #[test]
    fn erased_record_contract_borrows_only_the_fixed_row() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
logic fn inspect(index: Nat, kept: Seat(0)) -> Seat(0)
    needs(s: &Seat(index))
{ kept }
logic fn relay(row: Nat, pass: Seat(0)) -> Seat(0)
    needs(other: &Seat(1), here: &Seat(row))
{ inspect(row, pass) }
"#;
        for (program, expected) in [
            (source.to_owned(), true),
            (source.replace("here: &Seat(row)", "here: &Seat(2)"), false),
            (
                source.replace(
                    "needs(other: &Seat(1), here: &Seat(row))",
                    "needs(&Seat(row))",
                ),
                true,
            ),
            (
                source
                    .replace("needs(other: &Seat(1), here: &Seat(row))", "")
                    .replace("inspect(row, pass)", "inspect(0, pass)"),
                false,
            ),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn owned_record_contract_conserves_the_only_ticket() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
logic fn transfer(index: Nat) needs(Seat(index)) gives(Seat(index)) {}
logic fn relay(row: Nat) needs(pass: Seat(row)) gives(Seat(row)) {
    transfer(row);
    transfer(row);
}
"#;
        for (program, expected) in [
            (source.to_owned(), true),
            (source.replace("transfer(row);", "transfer(9);"), false),
            (
                source.replace("needs(pass: Seat(row))", "needs(pass: &Seat(row))"),
                false,
            ),
            (
                source.replace("gives(Seat(row))", "gives(Seat(row), Seat(row))"),
                false,
            ),
            (
                source.replace("gives(Seat(index))", "gives(Seat(0))"),
                false,
            ),
            (
                source.replace(
                    "needs(Seat(index)) gives(Seat(index))",
                    "needs(&mut Seat(index))",
                ),
                true,
            ),
            (
                source.replace(
                    "needs(Seat(index)) gives(Seat(index))",
                    "needs(&Seat(index), Seat(index)) gives(Seat(index))",
                ),
                false,
            ),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn proof_field_shorthand_supplies_the_named_proof() {
        let program = r#"struct Equal { x: u32, y: u32, same: @(x === y) }
fn pair(x: u32, y: u32) -> Equal
    needs(same: @(x === y), other: @(x === y)) { Equal { x, y, same } }
"#;
        check_record_call(program, true);
        check_record_call(
            &format!("{program}fn read(p: &Equal) gives(@(p.x === p.y)) {{ let h = p.same; }}"),
            true,
        );
        // Another valid proof is in scope. Shorthand cannot ask the
        // search procedure to silently substitute it for the wrong one.
        let bad = program.replace("needs(same: @(x === y)", "needs(same: @(x === x)");
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&bad));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).unwrap();
        let st = &mut c::new_store();
        let env = Env::of(st, 64, &own);
        let (program, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
        let err = c::check::check_program(st, &program.after(c::prelude())).unwrap_err();
        assert_eq!(err.rule, c::error::Rule::CheckConstruct, "{err:?}");
    }

    #[test]
    fn permission_fields_are_owned_and_specialized_at_their_siblings() {
        // The first carrier also owns a potentially linear payload.
        // The second has two instances of one permission at different indices.
        for program in [
            r#"#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
#[derive(!Discard)]
struct Pass<T: ?Discard> { seat: u32, ticket: Seat(seat), data: T }
fn wrap<T: ?Discard>(row: u32, ticket: Seat(row), data: T) -> Pass<T> { Pass { seat: row, ticket, data } }
fn move_over<T: ?Discard>(x: Pass<T>) -> Pass<T> {
    let Pass { seat: row, ticket, data } = x;
    wrap<T>(row, ticket, data)
}
"#,
            r#"#[derive(!Discard)]
perm Claim<T: ?Discard>(row: Nat) { saved: Snap<T> }
#[derive(!Discard)]
struct Header<T: ?Discard> { first: Claim<T>(1), n: u32, next: Claim<T>(n) }
fn own<T: ?Discard>(i: u32, a: Claim<T>(1), b: Claim<T>(i)) -> Header<T> {
    Header { n: i, next: b, first: a }
}
fn back<T: ?Discard>(x: Header<T>) -> Header<T> {
    let Header { first, n, next } = x;
    own<T>(n, first, next)
}
fn specific(i: u32, a: Claim<u32>(1), b: Claim<u32>(i)) -> Header<u32> {
    Header { n: i, next: b, first: a }
}
"#,
            r#"#[derive(!Discard)]
perm Claim(row: Nat) { saved: Nat }
#[derive(!Discard)]
struct Header { n: u32, permission: Claim(n) }
fn edit(n: u32, p: &mut Claim(n))
    gives(@(final!(p).saved === p.saved)) {}
fn read(n: u32, p: &Claim(n)) {}
fn keep(h: &mut Header)
    gives(@(final!(h).permission.saved === h.permission.saved)) {
    read(h.n, &h.permission);
    edit(h.n, &mut h.permission);
}
fn test(h: &Header) gives(@(snap!(h) === snap!(h))) {}
"#,
        ] {
            check_record_call(program, true);
        }
    }

    #[test]
    fn runtime_record_contract_conserves_the_only_ticket() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn transfer() needs(Seat(0)) gives(Seat(0)) {}
fn relay(flag: bool) needs(pass: Seat(0)) gives(Seat(0)) {
    transfer();
    transfer();
}
"#;
        for (program, expected) in [
            (
                source.replace("transfer();", "if flag { transfer(); }"),
                true,
            ),
            (
                source.replace(
                    "transfer();",
                    "if flag { transfer(); } else { transfer(); }",
                ),
                true,
            ),
            (
                source.replace("transfer();", "while flag { transfer(); }"),
                true,
            ),
            (
                source.replace(
                    "transfer();",
                    "loop { transfer(); if flag { continue; } break; }",
                ),
                true,
            ),
            (source.to_owned(), true),
            (
                source.replace("needs(pass: Seat(0))", "needs(pass: Seat(1))"),
                false,
            ),
            (
                source.replace("needs(pass: Seat(0))", "needs(pass: &Seat(0))"),
                false,
            ),
            (
                source.replace("gives(Seat(0)) {\n", "gives(Seat(0), Seat(0)) {\n"),
                false,
            ),
            (
                source.replace("needs(Seat(0)) gives(Seat(0))", "needs(&mut Seat(0))"),
                true,
            ),
            (
                source.replace(
                    "needs(Seat(0)) gives(Seat(0))",
                    "needs(&Seat(0), Seat(0)) gives(Seat(0))",
                ),
                false,
            ),
            (
                source
                    .replace("needs(Seat(0)) gives(Seat(0))", "needs(&Seat(0))")
                    .replace("transfer();", "if flag { transfer(); }"),
                true,
            ),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn explicit_record_contract_reserves_the_written_arguments_first() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn inspect() needs(spare: &Seat(1), used: Seat(1)) gives(Seat(1)) {}
fn relay() needs(first: Seat(1), second: Seat(1)) gives(Seat(1), Seat(1)) {
    inspect() # {used: second};
}
"#;
        let generic = source.replace(
            "inspect() needs(spare: &Seat(1), used: Seat(1)) gives(Seat(1))",
            "inspect<row: Nat>() needs(spare: &Seat(row), used: Seat(row)) gives(Seat(row))",
        );
        let ordinary = generic
            .replace(
                "() needs(spare: &Seat(row), used: Seat(row))",
                "(used: Seat(row)) needs(spare: &Seat(row))",
            )
            .replace("inspect() # {used: second}", "inspect(second)");
        for (program, expected) in [
            (ordinary.clone(), true),
            (
                ordinary.replace("second: Seat(1)", "second: Seat(2)"),
                false,
            ),
            (ordinary.replace(" needs(spare: &Seat(row))", ""), true),
            (generic.clone(), true),
            (generic.replace("inspect() #", "inspect<2>() #"), false),
            (generic.replace("\nfn ", "\nlogic fn "), true),
            (source.to_owned(), true),
            (source.replace("{used: second}", "(&first, second)"), true),
            (source.replace("{used: second}", "(&second, second)"), false),
            (source.replace("first: Seat(1)", "first: Seat(2)"), false),
            (source.replace("second: Seat(1)", "second: Seat(2)"), false),
            (source.replace("\nfn ", "\nlogic fn "), true),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn runtime_calls_interleave_with_erased_steps() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
logic fn forward(row: Nat) needs(Seat(row)) gives(got: Seat(row)) {}
logic fn take_back(row: Nat, s: Seat(row)) -> Seat(row) { s }
fn inspect() needs(&Seat(1)) {}
fn relay() -> u32 needs(Seat(1)) gives(Seat(1)) {
    forward(1);
    let () # {got: kept} = forward(1);
    inspect() # (&kept);
    let back = take_back(1, kept);
    inspect() # (&back);
    7u32
}
"#;
        for (program, expected) in [
            (source.to_owned(), true),
            (source.replace("forward(1);", "forward(2);"), false),
            (source.replace("(&back)", "(&kept)"), false),
            (source.replace("needs(Seat(1))", "needs(&Seat(1))"), false),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn named_record_outputs_come_from_the_selected_call() {
        let source = r#"
use std::perm::Fungible;
#[derive(!Discard)]
perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn forward() -> u32 needs(Seat(1), Seat(2)) gives(left: Seat(1), right: Seat(2)) { 7u32 }
fn inspect() needs(&Seat(2)) {}
fn relay() -> u32 needs(Seat(1), Seat(2)) gives(Seat(1), Seat(2)) {
    let n # {right: kept} = forward();
    inspect() # (&kept);
    n
}
"#;
        let erased = source
            .replace("\nfn ", "\nlogic fn ")
            .replace(" -> u32", "")
            .replace(" 7u32 ", "")
            .replace("let n #", "let () #")
            .replace("\n    n\n", "\n");
        for (program, expected) in [
            (erased.clone(), true),
            (erased.replace("{right: kept}", "{left: kept}"), false),
            (erased.replace("{right: kept}", "(_, kept)"), true),
            (source.to_owned(), true),
            (source.replace("{right: kept}", "(_, kept)"), true),
            (source.replace("{right: kept}", "{left: kept}"), false),
            (source.replace("{right: kept}", "(kept, _)"), false),
        ] {
            check_record_call(&program, expected);
        }
    }

    #[test]
    fn borrowed_deed_field_keeps_its_parent_and_exact_state() {
        let charter = include_str!("../tests/charter-laws.prvb")
            .split("logic fn empty_is_valid")
            .next()
            .unwrap()
            .replace(
                "use std::perm::Charter;",
                "use std::perm::{Asset, Charter, Deed};",
            )
            .replace("Piece::Empty => _", "Piece::Empty => { _ }");
        let source = format!(
            "{charter}\n{}",
            include_str!("../tests/borrowed-storage.prvb")
        );
        check_borrowed_source(&source);
    }

    fn check_borrowed_source(source: &str) {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).expect("typed trees");
        let std = std_trees(&resolved, &checked).expect("std");
        let st = &mut c::new_store();
        let env = Env::of(st, 64, &std).with(st, &own);
        let (p, _) = elaborate_program_with_origins(st, &env, &own).expect("deed read");
        let mut p = p.after(c::prelude());
        crate::from_typed::fill_holes(st, &mut p).expect("current deed");
        c::check::check_program(st, &p).expect("the selected field matches");
    }

    #[test]
    fn nested_permission_recovers_the_exact_saved_snapshot() {
        let program = r#"
#[derive(!Discard)]
perm Wrapper(id: Nat) { inner: Ticket(id) }
#[derive(!Discard)]
perm Ticket(id: Nat) { state: Nat }
logic fn save<id: Nat>(t: Ticket(id)) -> Wrapper(id) {
    Wrapper { inner: t }
}
logic fn recover<id: Nat>(w: Wrapper(id)) -> (t: Ticket(id), same: @(snap!(t) === snap!(w.inner))) {
    let Wrapper { inner } = w;
    (inner, _)
}
logic fn inspect<id: Nat>(t: &Ticket(id)) -> @(t.state === t.state) { _ }
logic fn borrow<id: Nat>(w: &Wrapper(id)) -> @(w.inner.state === w.inner.state) {
    inspect(&w.inner)
}
logic fn read_first<id: Nat>(w: Wrapper(id)) -> Ticket(id) {
    let _known = inspect(&w.inner);
    let Wrapper { inner } = w;
    inner
}
fn see<id: Nat>(t: &Ticket(id)) needs(@(t.state === id)) gives(@(t.state === id)) {}
fn relay<id: Nat>(w: &Wrapper(id))
    needs(@(w.inner.state === id)) gives(@(w.inner.state === id)) {
    see(&w.inner);
}
fn observe<id: Nat>(w: &Wrapper(id))
    needs(@(w.inner.state === id)) gives(@(w.inner.state === id)) {}
"#;
        check_record_call(program, true);
    }

    #[test]
    fn nested_permission_arguments_are_checked_in_both_call_modes() {
        check_record_call(include_str!("../tests/borrowed-wrapper.prvb"), true);
        check_borrowed_source(include_str!("../tests/borrowed-slot.prvb"));
    }

    #[test]
    fn permission_keeps_its_interval_and_contents() {
        check_borrowed_source(include_str!("../tests/permission-interval.prvb"));
    }

    #[test]
    fn permission_keeps_its_charter() {
        check_borrowed_source(include_str!("../tests/permission-charter.prvb"));
    }

    #[test]
    fn permission_borrow_projects_dependent_evidence_without_opening() {
        check_borrowed_source(include_str!("../tests/borrowed-evidence.prvb"));
    }

    #[test]
    fn permission_state_has_an_indexed_record_snapshot() {
        let text = r#"
#[derive(!Discard)]
perm Seat(row: Nat) { held: Nat }
fn inspect<row: Nat>(s: &Seat(row), t: &Seat(row)) needs(@(s.held === row)) gives(@(s.held === row)) {}
"#;
        for (source, expected) in [
            (text.to_owned(), true),
            (text.replace("gives(@(s.", "gives(@(t."), false),
            (
                text.replace("s: &Seat", "s: &mut Seat")
                    .replace("gives(@(s.", "gives(@(final!(s)."),
                true,
            ),
            (text.replace("s: &Seat", "s: Seat"), false),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::of(st, 64, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).expect("elaboration");
            assert_eq!(p.records.len(), 1);
            let r = p.records.iter().next().unwrap();
            assert!(r.linear);
            assert_eq!(r.indices[0].0, "row");
            assert_eq!(r.values[0].0, "held");
            assert!(r.fields.is_empty());
            let mut p = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut p);
            assert_eq!(result.is_ok(), expected, "{source}: {result:?}");
            if expected {
                c::check::check_program(st, &p).expect("Core checks the proof");
            }
        }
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

    fn heap_declarations() -> Vec<proverb_typed::TypedDecl> {
        use proverb_resolve::PackageSource;
        let mut packages = proverb_resolve::with_std(PackageSource::from_example("fn test() {}"));
        let mem = packages
            .iter_mut()
            .find(|p| p.standard)
            .unwrap()
            .files
            .iter_mut()
            .find(|(_, t)| t.contains("mem.heap_deed"))
            .unwrap();
        mem.1.push_str(include_str!("../tests/heap-storage.prvb"));
        let resolved = proverb_resolve::resolve(packages);
        let checked = proverb_types::check_with_locals(&resolved, 1);
        for (file, info) in resolved.world.files.iter().zip(&checked.files) {
            if file.text.contains("mem.heap_deed") {
                assert!(info.diags.is_empty(), "{:?}", info.diags);
            }
        }
        std_trees(&resolved, &checked).expect("typed storage declarations")
    }

    #[test]
    fn spare_capacity_preserves_the_interval_and_checks_both_sides_of_the_cut() {
        use c::error::Rule;
        let std = heap_declarations();
        let st = &mut c::new_store();
        let env = Env::of(st, 64, &std);
        let bad = [
            ("std::mem::probe_bad_cancel", Rule::ElabHole),
            ("std::mem::probe_shift", Rule::CheckPack),
            ("std::mem::probe_no_suffix", Rule::ElabHole),
            ("std::mem::probe_no_prefix", Rule::ElabHole),
            ("std::mem::probe_no_bound", Rule::ElabHole),
        ];
        let invalid = |path: &str| bad.iter().any(|(name, _)| *name == path);
        let declarations: Vec<_> = std
            .iter()
            .filter(|d| {
                let path = d.path_of(d.path);
                invalid(path)
                    || matches!(
                        path,
                        "std::logical::List"
                            | "std::logical::len"
                            | "std::logical::get"
                            | "std::logical::map_list"
                            | "std::partial::Slot"
                            | "std::partial::Slot::write"
                            | "std::mem::Frac"
                            | "std::mem::whole_share"
                            | "std::mem::HeapRangeDeed"
                            | "std::mem::StorageRange"
                            | "std::mem::storage_slice_mut"
                            | "std::mem::snap_empty"
                            | "std::mem::countdown"
                            | "std::mem::empty_slots"
                            | "std::mem::UninitRange"
                            | "std::mem::unpack_empty_range"
                            | "std::mem::pack_empty_range"
                            | "std::mem::Spare"
                            | "std::mem::begin_spare"
                            | "std::mem::spare_slots"
                            | "std::mem::VacantSpare"
                            | "std::mem::cancel_spare"
                            | "std::mem::CommittedSpare"
                            | "std::mem::commit_spare"
                            | "std::mem::probe_spare_put"
                            | "std::mem::probe_abort"
                    )
            })
            .cloned()
            .collect();
        let (program, _) = elaborate_program_with_origins(st, &env, &declarations).unwrap();
        let mut p = program.after(c::prelude());
        let (fills, errors) =
            c::check::check_program_each(st, &p, Some(&crate::from_typed::FactSearch)).unwrap();
        for (name, rule) in bad {
            let err = errors
                .iter()
                .find(|e| e.decl == name)
                .unwrap_or_else(|| panic!("missing error for {name}: {errors:?}"));
            assert_eq!(err.rule, rule, "{err:?}");
        }
        assert_eq!(errors.len(), bad.len(), "{errors:?}");
        // Replay the proofs in the valid functions without proof search
        // or access to a declaration whose body failed.
        p.bodies.retain(|(name, _)| !invalid(name));
        p.fns.retain(|(name, _)| !invalid(name));
        for client in [
            "std::mem::probe_spare_put",
            "std::mem::probe_abort",
            "std::mem::commit_spare",
        ] {
            assert!(p.bodies.iter().any(|(name, _)| name == client), "{client}");
        }
        let p = p.filled(st, &fills);
        c::check::check_program(st, &p).expect("replay the reservation proofs");
    }

    #[test]
    fn heap_storage_preserves_identity_authority_and_final_state() {
        use c::error::Rule;
        let std = heap_declarations();
        let st = &mut c::new_store();
        let env = Env::of(st, 64, &std);
        let mut declarations: Vec<_> = std
            .iter()
            .filter(|d| {
                d.path_of(d.path).starts_with("std::mem::impl#")
                    || matches!(
                        d.path_of(d.path),
                        "std::logical::List"
                            | "std::logical::len"
                            | "std::logical::get"
                            | "std::mem::Uninit"
                            | "std::logical::map_list"
                            | "std::mem::UninitRange"
                            | "std::logical::len_map"
                            | "std::logical::len_cons"
                            | "std::logical::map_cons"
                            | "std::logical::to_nat"
                            | "std::logical::get_at"
                            | "std::logical::get_map"
                            | "std::logical::predecessor"
                            | "std::logical::get_cons_succ"
                            | "std::logical::get_cons_at_succ"
                            | "std::logical::get_cons_positive"
                            | "std::logical::get_cons_zero"
                            | "std::logical::get_cons_first"
                            | "std::mem::Range"
                            | "std::mem::snap_full"
                            | "std::mem::occupied"
                            | "std::mem::full_length"
                            | "std::mem::occupied_at"
                            | "std::mem::empty_slots_at"
                            | "std::mem::empty_state_at"
                            | "std::mem::occupied_state_at"
                            | "std::mem::empty_slot_at"
                            | "std::mem::full_slot_at"
                            | "std::mem::write_empty_slot_at"
                            | "std::mem::read_slot_at"
                            | "std::mem::read_live_slot_at"
                            | "std::mem::read_live_slice"
                            | "std::mem::edit_full_slice"
                            | "std::partial::get_mut"
                            | "std::partial::get"
                            | "std::mem::empty_slots"
                            | "std::mem::snap_empty"
                            | "std::mem::countdown"
                            | "std::mem::matching_empty_slots"
                            | "std::mem::pack_empty_range"
                            | "std::mem::unpack_empty_range"
                            | "std::mem::probe_retain_range"
                            | "std::mem::probe_zero"
                            | "std::mem::probe_one"
                            | "std::mem::PointsTo"
                            | "std::mem::pack_empty"
                            | "std::mem::pack_full"
                            | "std::mem::unpack_empty"
                            | "std::mem::unpack_full"
                            | "std::mem::read_owned"
                            | "std::mem::take_owned"
                            | "std::mem::take_slot"
                            | "std::mem::write_slot"
                            | "std::mem::HeapDeed"
                            | "std::mem::Storage"
                            | "std::mem::storage_mut"
                            | "std::mem::storage_ref"
                            | "std::mem::read_slot"
                            | "std::mem::edit_slot"
                            | "std::mem::HeapRangeDeed"
                            | "std::mem::StorageRange"
                            | "std::mem::storage_slice"
                            | "std::mem::storage_slice_mut"
                            | "std::partial::Slot::get"
                            | "std::partial::Slot::get_mut"
                            | "std::mem::Frac"
                            | "std::mem::Frac::half"
                            | "std::mem::whole_share"
                            | "std::partial::Slot"
                            | "std::partial::Slot::write"
                            | "std::partial::Slot::take"
                            | "std::partial::Slot::finish"
                    )
            })
            .cloned()
            .collect();
        // The span proof in StorageRange entails lo <= hi. No
        // separate bound is required when forwarding the same interval.
        declarations.push(
            std.iter()
                .find(|d| d.path_of(d.path) == "std::mem::probe_region_order")
                .unwrap()
                .clone(),
        );
        let (p, _) = elaborate_program_with_origins(st, &env, &declarations).unwrap();
        let mut p = p.after(c::prelude());
        crate::from_typed::fill_holes(st, &mut p).expect("ordered span");
        c::check::check_program(st, &p).expect("checked span");
        declarations.pop();
        // Keep the checked body and its proof terms fixed. A tag
        // for the sibling cannot justify a write here, and returning
        // a different payload cannot satisfy the same certificate.
        let update = "std::mem::probe_region_update";
        declarations.push(
            std.iter()
                .find(|d| d.path_of(d.path) == update)
                .unwrap()
                .clone(),
        );
        let (p, _) = elaborate_program_with_origins(st, &env, &declarations).unwrap();
        let mut p = p.after(c::prelude());
        crate::from_typed::fill_holes(st, &mut p).expect("indexed write");
        c::check::check_program(st, &p).expect("checked update");
        for (before, after) in [("i", "j"), ("v", "other")] {
            let mut bad = p.clone();
            let (_, sig) = bad.fns.find_mut(|(name, _)| name == update).unwrap();
            let mut replace = vec![(before.to_owned(), c::terms::mk::var(st, after))];
            let target = if before == "i" {
                // Transport the bound as well, so the sibling tag
                // remains a well-typed premise.
                let [_, first, second, tag] = &mut sig.needs[..] else {
                    panic!("unexpected write contract")
                };
                replace.push((first.name.clone(), c::terms::mk::var(st, &second.name)));
                &mut tag.ty
            } else {
                &mut sig.gives.last_mut().unwrap().1
            };
            let changed = target.subst(st, &replace);
            assert_ne!(changed, *target);
            *target = changed;
            let err = c::check::check_program(st, &bad).unwrap_err();
            assert_eq!(err.decl, update, "{err:?}");
            let (expected, site) = if before == "i" {
                (Rule::CheckCall, 2)
            } else {
                (Rule::CheckJoin, 5)
            };
            assert_eq!((err.rule, err.path.as_slice()), (expected, &[site][..]));
        }
        declarations.pop();
        // These independent probes call only the checked definitions.
        // Collect all body errors without rechecking the same library for
        // every invalid call. Every expected error must still occur once.
        let expected = [
            ("half", Rule::CheckCall),
            ("switch", Rule::CheckCall),
            ("empty", Rule::ElabHole),
            ("stale", Rule::ElabHole),
            ("overlap", Rule::CheckHold),
            ("hole_read", Rule::ElabHole),
            ("edit_stale", Rule::ElabHole),
            ("half_edit", Rule::CheckCall),
            ("region_moved", Rule::CheckCall),
            ("region_shift", Rule::CheckCall),
            ("region_half", Rule::CheckCall),
            ("region_stale", Rule::ElabHole),
            ("region_reverse", Rule::CheckCall),
            ("region_unproved", Rule::ElabHole),
            ("owned_half", Rule::CheckCall),
            ("owned_wrong", Rule::ElabHole),
            ("mark_live_empty", Rule::ElabHole),
            ("agreement", Rule::ElabHole),
            ("wrong_interval", Rule::CheckCall),
            ("half_range", Rule::CheckCall),
            ("unknown_range", Rule::ElabHole),
            ("wrong_observation", Rule::ElabHole),
            ("unrelated_empty", Rule::ElabHole),
            ("view_wrong_index", Rule::ElabHole),
            ("view_no_bound", Rule::ElabHole),
            ("view_fraction", Rule::CheckCall),
            ("view_stale", Rule::ElabHole),
        ];
        let base = declarations.len();
        for (name, _) in expected {
            let path = format!("std::mem::probe_{name}");
            declarations.push(
                std.iter()
                    .find(|d| d.path_of(d.path) == path)
                    .unwrap()
                    .clone(),
            );
        }
        let (p, _) = elaborate_program_with_origins(st, &env, &declarations).unwrap();
        let (_, errors) = c::check::check_program_each(
            st,
            &p.after(c::prelude()),
            Some(&crate::from_typed::FactSearch),
        )
        .unwrap();
        for (name, rule) in expected {
            let path = format!("std::mem::probe_{name}");
            let err = errors
                .iter()
                .find(|err| err.decl == path)
                .unwrap_or_else(|| panic!("missing error for {path}: {errors:?}"));
            assert_eq!(err.rule, rule, "{err:?}");
        }
        assert_eq!(errors.len(), expected.len(), "{errors:?}");
        declarations.truncate(base);
        // No generated pack operation may construct a heap deed.
        declarations.push(
            std.iter()
                .find(|d| d.path_of(d.path) == "std::mem::probe_forge")
                .unwrap()
                .clone(),
        );
        assert!(elaborate_program_with_origins(st, &env, &declarations).is_err());
    }
}
