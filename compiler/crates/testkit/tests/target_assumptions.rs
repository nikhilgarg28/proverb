use proverb_resolve::{PackageSource, resolve, with_std_for_target};
use proverb_target::{Endian, PointerWidth, Target};

fn target(bits: u32) -> Target {
    Target {
        pointer_width: PointerWidth::from_bits(bits).unwrap(),
        ..Target::host()
    }
}
fn compile(text: &str, target: Target) -> proverb_erase::Program {
    let resolved = resolve(with_std_for_target(
        PackageSource::from_example(text),
        target,
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_for_target(&resolved, 1, true, target);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elab = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(elab.diags.is_empty(), "{}", elab.render(&resolved));
    assert_eq!(elab.program.target, Some(target));
    let checked = proverb_erase::Checked::new(&elab.program).unwrap();
    let ir = proverb_erase::erase(&checked, 1).unwrap();
    assert_eq!(ir.target, Some(target));
    ir
}

#[test]
fn receiver_snapshot_uses_selected_pointer_width() {
    let source = include_str!("../../elab/tests/snapshot-self-witness.prvb");
    let spelled_wide = source.replace("type Out = Snap<usize>;", "type Out = Snap<u64>;");
    for bits in [32, 64] {
        let target = target(bits);
        compile(source, target);
        let resolved = resolve(with_std_for_target(
            PackageSource::from_example(&spelled_wide),
            target,
        ));
        // the snapshot of a pointer-sized integer is the bounded integer
        // of the target's width: type checking decides
        let checked = proverb_types::check_for_target(&resolved, 1, true, target);
        if bits == 64 {
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
            assert!(
                elaborated.diags.is_empty(),
                "{}",
                elaborated.render(&resolved)
            );
        } else {
            assert!(checked.render(&resolved).contains("P0200"));
        }
    }
}
#[test]
fn selected_width_controls_literals_and_concrete_lowering() {
    for bits in [32, 64] {
        let t = target(bits);
        let ir = compile("fn size(x: usize) -> usize { x }", t);
        assert!(ir.types.iter().any(|ty| match ty {
            proverb_erase::Type::U32 => bits == 32,
            proverb_erase::Type::Integer {
                bits: b,
                signed: false,
            } => *b == bits,
            _ => false,
        }));
        let resolved = resolve(with_std_for_target(
            PackageSource::from_example("fn wide() -> usize { 4294967296usize }"),
            t,
        ));
        let checked = proverb_types::check_for_target(&resolved, 1, true, t);
        assert_eq!(
            checked.errors() == 0,
            bits == 64,
            "{}",
            checked.render(&resolved)
        );
        let resolved = resolve(with_std_for_target(
            PackageSource::from_example("fn nominal(x: u32) -> usize { x }"),
            t,
        ));
        assert!(proverb_types::check_for_target(&resolved, 1, true, t).errors() > 0);
    }
}
#[test]
fn generated_size_constants_and_byte_array_lengths_match_target() {
    let p = with_std_for_target(vec![], target(32)).pop().unwrap();
    let usize = &p
        .files
        .iter()
        .find(|(p, _)| p == "prim/usize.prvb")
        .unwrap()
        .1;
    assert!(usize.contains("MAX: usize = 4294967295usize"));
    assert!(usize.contains("[u8; 4]"));
    assert!(!usize.contains("18446744073709551615"));
    let isize = &p
        .files
        .iter()
        .find(|(p, _)| p == "prim/isize.prvb")
        .unwrap()
        .1;
    assert!(isize.contains("MIN: isize = -2147483648isize"));
}
#[test]
fn emitted_c_retains_assumptions_and_rejects_retargeting() {
    let t = Target::host();
    let ir = compile("fn main() -> u32 { 0u32 }", t);
    let options = proverb_backend_c::Options::model_memory();
    let c = proverb_backend_c::emit(&ir, &options).unwrap();
    assert!(c.contains("Proverb target pointer width mismatch"));
    let check = |text: &str| {
        use std::io::Write;
        let mut child = std::process::Command::new("cc")
            .args(["-std=c11", "-x", "c", "-fsyntax-only", "-"])
            .stdin(std::process::Stdio::piped())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(text.as_bytes())
            .unwrap();
        child.wait().unwrap().success()
    };
    assert!(check(&c));
    let mut wrong = ir.clone();
    wrong.target.as_mut().unwrap().pointer_width = if t.pointer_width == PointerWidth::W64 {
        PointerWidth::W32
    } else {
        PointerWidth::W64
    };
    assert!(!check(&proverb_backend_c::emit(&wrong, &options).unwrap()));
    wrong.target.as_mut().unwrap().pointer_width = t.pointer_width;
    wrong.target.as_mut().unwrap().endian = if t.endian == Endian::Little {
        Endian::Big
    } else {
        Endian::Little
    };
    assert!(!check(&proverb_backend_c::emit(&wrong, &options).unwrap()));
}

#[test]
fn native_backend_rejects_a_different_target() {
    if !cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        return;
    }
    let mut ir = compile("fn main() -> u32 { 0u32 }", Target::host());
    ir.target.as_mut().unwrap().pointer_width = PointerWidth::W32;
    let result = proverb_backend_cranelift::emit(
        &ir,
        &proverb_backend_c::Options::model_memory(),
        &Default::default(),
    );
    assert!(result.err().unwrap().contains("target assumptions"));
    let result = proverb_backend_llvm::emit(
        &ir,
        &proverb_backend_c::Options::model_memory(),
        &Default::default(),
    );
    assert!(result.err().unwrap().contains("target assumptions"));
}

#[test]
fn boolean_order_runs_from_source_through_both_backends() {
    let source = "fn less(a: bool, b: bool) -> bool { a < b } fn main() -> bool { less(false, true) && !less(true, false) && !less(false, false) && !less(true, true) }";
    let r = resolve(PackageSource::from_example(source));
    let c = proverb_types::check_with_locals(&r, 1);
    assert_eq!(r.errors() + c.errors(), 0);
    let e = proverb_elab::elaborate(&r, &c, 1);
    assert!(e.diags.is_empty(), "{}", e.render(&r));
    for optimized in [false, true] {
        assert_eq!(
            proverb_testkit::run_program(&e.program, optimized, true)
                .unwrap()
                .trim(),
            "returns true"
        );
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            assert_eq!(
                proverb_testkit::run_cranelift(&e.program, optimized)
                    .unwrap()
                    .trim(),
                "returns true"
            );
        }
    }
}

#[test]
fn target_integer_operations_use_the_selected_width() {
    for bits in [32, 64] {
        for signed in [false, true] {
            let ty = if signed { "isize" } else { "usize" };
            let ir = compile(
                &format!("fn f(x: {ty}, n: u32) -> {ty} {{ assert(n < {bits}); (x << n) >> n }}"),
                target(bits),
            );
            let c =
                proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory()).unwrap();
            assert!(c.contains(&format!("sizeof(void *) * CHAR_BIT == {bits}")));
        }
    }
}
