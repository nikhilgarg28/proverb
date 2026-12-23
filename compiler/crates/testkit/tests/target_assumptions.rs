use proverb_resolve::{PackageSource, resolve, with_std_for_target};
use proverb_target::{Endian, PointerWidth, Target};

fn target(bits: u32) -> Target {
    Target::new(
        PointerWidth::from_bits(bits).unwrap(),
        Target::host().endian,
    )
}

#[path = "common/source.rs"]
mod source;

fn compile(text: &str, target: Target) -> proverb_erase::Program {
    use proverb_erase::chapter13::{Specialization, erase_with};
    proverb_testkit::checked::with_program(text, target, |checked, _| {
        assert_eq!(
            checked.program().pointer_width,
            Some(target.pointer_width.bits())
        );
        let ir = erase_with(&checked, target, Specialization::AlwaysSpecialize, 1).unwrap();
        assert_eq!(ir.target, Some(target));
        ir
    })
    .unwrap()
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
            compile(&spelled_wide, target);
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
    let prim = &p
        .files
        .iter()
        .find(|(p, _)| p == "std/prim.prvb")
        .unwrap()
        .1;
    let usize = prim.split_once("impl usize {").unwrap().1;
    assert!(usize.contains("MAX: usize = 4294967295usize"));
    assert!(usize.contains("[u8; 4]"));
    assert!(!usize.contains("18446744073709551615"));
    let isize = prim.split_once("impl isize {").unwrap().1;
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
    // std's own functions use pointer-sized integers, so a program of the
    // other width is compiled for it: changing only its target is invalid IR.
    let other = target(if t.pointer_width == PointerWidth::W64 {
        32
    } else {
        64
    });
    let wrong = compile("fn main() -> u32 { 0u32 }", other);
    assert!(!check(&proverb_backend_c::emit(&wrong, &options).unwrap()));
    let mut wrong = ir.clone();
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
    let ir = compile("fn main() -> u32 { 0u32 }", target(32));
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
    source::compare(source, "returns true", false);
}

#[test]
fn target_integer_operations_use_the_selected_width() {
    for bits in [32, 64] {
        for signed in [false, true] {
            let ty = if signed { "isize" } else { "usize" };
            let ir = compile(
                &format!(
                    "fn f(x: {ty}, n: u32) -> {ty} needs(Abort) {{ assert(n < {bits}); x.wrapping_shl(n) >> n }}"
                ),
                target(bits),
            );
            let c =
                proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory()).unwrap();
            assert!(c.contains(&format!("sizeof(void *) * CHAR_BIT == {bits}")));
        }
    }
}
