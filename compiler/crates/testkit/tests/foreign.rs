//! Compile callers separately: no inclusion of the generated implementation.
use proverb_core::{Linkage, Program, Term};
use proverb_erase::{Checked, erase};
use proverb_testkit::{fixtures, run_bounded, test_options};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn fixture(name: &str) -> Program {
    fixtures()
        .into_iter()
        .find(|(_, f)| f.name == name)
        .unwrap()
        .1
        .program
}
struct Build(PathBuf);
impl Build {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../target/runs")
            .join(format!(
                "foreign-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }
    fn command(&self, tool: &str, args: &[&str], name: &str, success: bool) -> Output {
        let output = run_bounded(
            Command::new(tool).args(args).current_dir(&self.0),
            30,
            &self.0,
            name,
        )
        .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{tool} {args:?}: {}\nartifacts: {}",
            String::from_utf8_lossy(&output.stderr),
            self.0.display()
        );
        output
    }
    fn cc(&self, args: &[&str], name: &str, success: bool) {
        self.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            args,
            name,
            success,
        );
    }
    fn library(&self, p: &Program) -> proverb_erase::ir::Program {
        let ir = erase(&Checked::new(p).unwrap(), 1).unwrap();
        self.write(
            "library.c",
            &proverb_backend_c::emit(&ir, &test_options()).unwrap(),
        );
        self.write("library.h", &proverb_backend_c::header(&ir).unwrap());
        self.cc(
            &[
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-O0",
                "-fPIC",
                "-c",
                "library.c",
                "-o",
                "library.o",
            ],
            "library",
            true,
        );
        ir
    }
    fn native_library(&self, p: &Program, llvm: bool) -> proverb_erase::ir::Program {
        let ir = erase(&Checked::new(p).unwrap(), 1).unwrap();
        let object = if llvm {
            proverb_backend_llvm::emit(
                &ir,
                &test_options(),
                &proverb_backend_llvm::NativeOptions {
                    optimize: true,
                    retain_ir: false,
                },
            )
            .unwrap()
            .object
        } else {
            proverb_backend_cranelift::emit(&ir, &test_options(), &Default::default())
                .unwrap()
                .object
        };
        fs::write(self.0.join("library.o"), object).unwrap();
        self.write("library.h", &proverb_backend_c::header(&ir).unwrap());
        ir
    }
    fn caller(&self, source: &str) {
        self.write("caller.c", source);
        self.cc(
            &[
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-c",
                "caller.c",
                "-o",
                "caller.o",
            ],
            "caller",
            true,
        );
        self.cc(&["caller.o", "library.o", "-o", "caller"], "link", true);
        self.command("./caller", &[], "run", true);
    }
}
impl Drop for Build {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
}

#[test]
fn separate_c_caller_and_shared_library_see_only_named_exports() {
    check_named_exports("c");
    check_named_exports("cranelift");
    check_named_exports("llvm");
}
fn check_named_exports(backend: &str) {
    let mut p = fixture("an extern scalar struct by value");
    let exported = p
        .fns
        .iter()
        .find(|f| f.name == "foreign_identity")
        .unwrap()
        .clone();
    let mut callback = exported.clone();
    callback.name = "private_callback".into();
    callback.linkage = Linkage::C;
    p.fns.push(callback);
    let build = Build::new();
    let ir = if backend != "c" {
        build.native_library(&p, backend == "llvm")
    } else {
        build.library(&p)
    };
    build.caller("#include \"library.h\"\n#include \"library.h\"\nint main(void) { ProverbPair p = { .value = 42, .flag = true }; return proverb_identity(p) == 42 ? 0 : 1; }\n");
    // Check the same interface on a shared object, without a C entry main.
    build.cc(
        &["-shared", "library.o", "-o", "library.so"],
        "shared",
        true,
    );
    build.cc(
        &[
            "caller.o",
            "./library.so",
            "-Wl,-rpath,$ORIGIN",
            "-o",
            "dynamic-caller",
        ],
        "dynamic-link",
        true,
    );
    build.command("./dynamic-caller", &[], "dynamic-run", true);
    let symbols = build.command(
        "nm",
        &["-D", "--defined-only", "library.so"],
        "symbols",
        true,
    );
    let names: Vec<_> = String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .map(|line| line.split_whitespace().last().unwrap().to_owned())
        .collect();
    assert_eq!(names, ["proverb_identity"]);
    let id = ir
        .functions
        .iter()
        .position(|f| f.name == "foreign_identity")
        .unwrap();
    build.write("bad.c", &format!("#include <stdint.h>\nextern uint32_t pv_f{id}(void);\nint main(void) {{ return (int)pv_f{id}(); }}\n"));
    build.cc(
        &["-std=c11", "bad.c", "library.o", "-o", "bad"],
        "private-link",
        false,
    );
    let header = fs::read_to_string(build.0.join("library.h")).unwrap();
    assert!(!header.contains("private_callback") && !header.contains("pv_c"));
}

#[test]
fn standalone_types_aliases_and_private_nested_layouts_are_usable() {
    let build = Build::new();
    build.library(&fixture("a standalone published struct and aliases"));
    build.caller("#include \"library.h\"\nint main(void) { ProverbCount n = 42; ProverbAlias p = { .value = n, .flag = true }; return p.value == 42 && p.flag ? 0 : 1; }\n");
    let other_header = fs::read_to_string(build.0.join("library.h")).unwrap();
    let build = Build::new();
    build.write("other.h", &other_header);
    build.library(&fixture("nested extern types qualify recursively"));
    build.caller("#include \"other.h\"\n#include \"library.h\"\nint main(void) { ProverbAlias extra = { .value = 42, .flag = true }; (void)extra; ProverbOuter x = { .inner = { .value = 42 } }; ProverbOuter y = proverb_identity(x); return y.inner.value == 42 ? 0 : 1; }\n");
}

#[test]
fn void_results_have_c_void_prototypes() {
    let build = Build::new();
    build.library(&fixture("a void foreign export"));
    build.caller("#include \"library.h\"\nint main(void) { void (*f)(void) = proverb_identity; f(); return 0; }\n");
}

#[test]
fn original_contract_is_checked_before_building_the_test_entry() {
    let mut p = fixture("plain values");
    p.fns
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .needs_p
        .push(Term::Bool(true));
    // The requirement is legal for an ordinary checked function, but cannot
    // disappear when the test tool creates an unchecked host call to it.
    assert!(Checked::new(&p).is_ok());
    assert!(
        proverb_testkit::run_program(&p, false, false)
            .unwrap_err()
            .contains("logical requirements")
    );
    assert!(
        proverb_testkit::run_cranelift(&p, false)
            .unwrap_err()
            .contains("logical requirements")
    );
}

#[test]
fn public_names_are_validated_before_insertion_in_c() {
    for name in [
        "x); abort();",
        "malloc",
        "memcpy",
        "memmove",
        "memset",
        "pv_f0",
        "_Reserved",
        "bool",
    ] {
        let mut p = fixture("a named scalar foreign export");
        p.fns
            .iter_mut()
            .find(|f| f.name == "foreign_identity")
            .unwrap()
            .linkage = Linkage::Export(name.into());
        let ir = erase(&Checked::new(&p).unwrap(), 1).unwrap();
        assert!(
            proverb_backend_c::emit(&ir, &test_options())
                .unwrap_err()
                .contains("C identifier")
        );
        assert!(proverb_backend_c::header(&ir).is_err());
        assert!(
            proverb_backend_cranelift::emit(&ir, &test_options(), &Default::default()).is_err()
        );
    }
}

#[test]
fn source_qualifications_survive_elaboration_to_the_separate_c_interface() {
    let source = include_str!("../../elab/tests/ui/extern/app/main.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    let p = &lowered.program;
    for (name, linkage) in [
        ("first", Linkage::Export("first".into())),
        ("callback", Linkage::C),
        ("module_callback", Linkage::C),
        ("package_callback", Linkage::C),
        ("ordinary_public", Linkage::Internal),
    ] {
        assert_eq!(p.fn_(name).unwrap().linkage, linkage);
    }
    assert_eq!(
        p.struct_("Pair").unwrap().linkage,
        Linkage::Export("Pair".into())
    );
    assert_eq!(p.struct_("Ordinary").unwrap().linkage, Linkage::Internal);
    assert_eq!(p.type_exports.len(), 2);
    assert_eq!(
        serde_json::to_string(p).unwrap(),
        serde_json::to_string(&proverb_elab::elaborate(&resolved, &checked, 8).program).unwrap()
    );
    for backend in ["c", "cranelift", "llvm"] {
        let build = Build::new();
        if backend != "c" {
            build.native_library(p, backend == "llvm");
        } else {
            build.library(p);
        }
        build.caller("#include \"library.h\"\nint main(void) { PairAlias p = { .value = 42, .flag = true }; Count n = first(p); nothing(); return n == 42 && guarded(42, 0) == 0 && guarded(42, 2) == 21 && with_fact(9) == 9 ? 0 : 1; }\n");
        let header = fs::read_to_string(build.0.join("library.h")).unwrap();
        assert!(
            !header.contains("callback")
                && !header.contains("Ordinary")
                && !header.contains("ordinary_public")
                && !header.contains("divide")
        );
    }
}

#[test]
fn publication_is_validated_by_the_backend_not_the_core_checker() {
    let cases = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/publication");
    for path in fs::read_dir(cases).unwrap().map(|e| e.unwrap().path()) {
        if path.extension().is_none_or(|x| x != "json") {
            continue;
        }
        let p: Program = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        assert_backend_rejects_publication(&p);
    }
    let mut p = fixture("a standalone published struct and aliases");
    // A nonempty runtime layout must not conceal a removed logical field.
    p.structs.last_mut().unwrap().fields.push((
        "proof".into(),
        proverb_core::Ty::Perm("K".into(), Term::Nat(0)),
    ));
    assert_backend_rejects_publication(&p);
    let mut p = fixture("plain values");
    p.type_exports.push((
        "Proof".into(),
        proverb_core::Ty::Perm("K".into(), Term::Nat(0)),
    ));
    assert_backend_rejects_publication(&p);
    let mut p = fixture("a standalone published struct and aliases");
    p.type_exports
        .push(("ProverbPair".into(), proverb_core::Ty::Int(32)));
    assert_backend_rejects_publication(&p);
    for copy in [false, true] {
        let mut p = fixture("a standalone published struct and aliases");
        let d = p.structs.last_mut().unwrap();
        d.copy = copy;
        d.plain = !copy;
        assert_backend_rejects_publication(&p);
    }
    let mut p = fixture("a named scalar foreign export");
    p.fns
        .iter_mut()
        .find(|f| f.name == "foreign_identity")
        .unwrap()
        .linkage = Linkage::Export(String::new());
    assert_backend_rejects_publication(&p);
}

fn assert_backend_rejects_publication(p: &Program) {
    assert!(proverb_core::check_program(p).is_ok());
    let ir = erase(&Checked::new(p).unwrap(), 1).unwrap();
    assert!(
        proverb_backend_llvm::emit(&ir, &test_options(), &Default::default()).is_err(),
        "publication reached LLVM generation"
    );
    assert!(
        proverb_backend_c::emit(&ir, &test_options()).is_err(),
        "publication reached C generation"
    );
    assert!(
        proverb_backend_c::header(&ir).is_err(),
        "publication reached a C header"
    );
    assert!(
        proverb_backend_cranelift::emit(&ir, &test_options(), &Default::default()).is_err(),
        "publication reached native generation"
    );
}

#[test]
fn unpublished_source_names_fail_in_separate_c_callers() {
    let source = include_str!("../../../../litmus/conservative-extern/publication.accept.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    let build = Build::new();
    build.library(&lowered.program);
    build.caller("#include \"library.h\"\nint main(void) { Public x = { .value = 42 }; return published(x.value) == 42 ? 0 : 1; }\n");
    let bad_type = include_str!("../../../../litmus/conservative-extern/private-type.reject.c");
    for name in ["Private", "ModuleType", "PackageType", "Ordinary"] {
        build.write("bad-type.c", &bad_type.replace("Private", name));
        let out = build.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            &[
                "-std=c11",
                "-Werror",
                "-c",
                "bad-type.c",
                "-o",
                "bad-type.o",
            ],
            "unpublished-type",
            false,
        );
        assert!(String::from_utf8_lossy(&out.stderr).contains(name));
    }
    let bad_function =
        include_str!("../../../../litmus/conservative-extern/private-function.reject.c");
    for name in [
        "private_function",
        "module_function",
        "package_function",
        "ordinary_function",
    ] {
        build.write(
            "bad-function.c",
            &bad_function.replace("private_function", name),
        );
        build.cc(
            &[
                "-std=c11",
                "-Werror",
                "-c",
                "bad-function.c",
                "-o",
                "bad-function.o",
            ],
            "unpublished-prototype",
            true,
        );
        let out = build.command(
            &std::env::var("CC").unwrap_or("cc".into()),
            &["bad-function.o", "library.o", "-o", "bad-function"],
            "unpublished-function",
            false,
        );
        assert!(String::from_utf8_lossy(&out.stderr).contains(name));
    }
}
