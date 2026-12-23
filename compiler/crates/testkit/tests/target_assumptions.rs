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

/// Sizes and alignments that differ between targets, each proved from the
/// layout the checker computes: `proved` holds a call of `sized` for each.
fn layout_source(proved: &[(&str, u32, u32)]) -> String {
    let calls: String = proved
        .iter()
        .map(|(ty, size, align)| format!("    if !sized<{ty}>({size}, {align}) {{ return 1; }}\n"))
        .collect();
    format!(
        "use foundation::mem::{{align_of, layout_align, layout_size, size_of}};
struct After<T> {{ a: u8, b: T }}
fn sized<T>(size: usize, align: usize) -> bool
    needs(@(size === layout_size<T>() && align === layout_align<T>()))
{{
    size_of<T>() == size && align_of<T>() == align
}}
fn main() -> u32 {{
{calls}    0
}}
"
    )
}

/// What the C compiler of `triple` says of the program's C. Clang compiles
/// for every target and has the headers that belong to the compiler; the C
/// library's are declared here, since a machine has only its own.
fn cross_compile(triple: &str, c: &str) -> Result<(), String> {
    use std::io::Write;
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in [
        (
            "stdlib.h",
            "#include <stddef.h>\nvoid *malloc(size_t); void *aligned_alloc(size_t, size_t); void free(void *);\n_Noreturn void abort(void); _Noreturn void exit(int);\n",
        ),
        (
            "string.h",
            "#include <stddef.h>\nvoid *memcpy(void *, const void *, size_t); void *memmove(void *, const void *, size_t);\nvoid *memset(void *, int, size_t); int memcmp(const void *, const void *, size_t);\n",
        ),
        (
            "stdio.h",
            "typedef struct file FILE; extern FILE *stderr;\nint fprintf(FILE *, const char *, ...); int fputs(const char *, FILE *); int fputc(int, FILE *);\n",
        ),
    ] {
        std::fs::write(dir.path().join(name), text).unwrap();
    }
    let mut child = std::process::Command::new("clang")
        .args([
            "-std=c11",
            "-ffreestanding",
            "-nostdlibinc",
            "-fsyntax-only",
        ])
        .arg(format!("--target={triple}"))
        .arg("-I")
        .arg(dir.path())
        .args(["-x", "c", "-"])
        .stdin(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("clang compiles C for other targets");
    child.stdin.take().unwrap().write_all(c.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    match out.status.success() {
        true => Ok(()),
        false => Err(String::from_utf8_lossy(&out.stderr).into_owned()),
    }
}

/// The checker, the backends and the target's C compiler give every type one
/// layout: the proofs hold, and so do the assertions the C carries on the
/// size and alignment of each type of the program and of the library.
fn one_layout(triple: &str, proved: &[(&str, u32, u32)], wrong: (&str, u32, u32)) {
    let target = Target::from_triple(triple).unwrap();
    let ir = compile(&layout_source(proved), target);
    let emit = |ir: &proverb_erase::Program| {
        proverb_backend_c::emit(ir, &proverb_backend_c::Options::model_memory()).unwrap()
    };
    if let Err(e) = cross_compile(triple, &emit(&ir)) {
        panic!("{triple}: {e}");
    }
    let refused =
        proverb_testkit::checked::with_program(&layout_source(&[wrong]), target, |_, _| ());
    assert!(refused.is_err(), "{triple}: a proof of {wrong:?}");
    // laid out as another target of its pointer width would, the program
    // does not compile
    let mut other = ir;
    let align = &mut other.target.as_mut().unwrap().scalar_align;
    align.u128 = if align.u128 == 16 { 8 } else { 16 };
    let error = cross_compile(triple, &emit(&other)).unwrap_err();
    assert!(error.contains("Proverb layout rule mismatch"), "{error}");
}

#[test]
fn i686_aligns_scalars_of_64_bits_to_4_bytes() {
    one_layout(
        "i686-unknown-linux-gnu",
        &[
            ("u64", 8, 4),
            ("After<i64>", 12, 4),
            ("After<f64>", 12, 4),
            ("After<u128>", 32, 16),
            ("After<usize>", 8, 4),
            ("Option<u64>", 12, 4),
            ("[After<u64>; 3]", 36, 4),
            ("(u8, (u16, f64))", 16, 4),
        ],
        ("After<u64>", 16, 8),
    );
}

#[test]
fn s390x_aligns_scalars_of_128_bits_to_8_bytes() {
    one_layout(
        "s390x-unknown-linux-gnu",
        &[
            ("u128", 16, 8),
            ("After<i128>", 24, 8),
            ("After<u64>", 16, 8),
            ("After<f64>", 16, 8),
            ("After<usize>", 16, 8),
            ("Option<u128>", 24, 8),
            ("[After<u128>; 3]", 72, 8),
        ],
        ("After<u128>", 32, 16),
    );
}

/// The other rule for 32-bit x86, and that of every other 32-bit target.
#[test]
fn i686_windows_aligns_scalars_to_their_size() {
    one_layout(
        "i686-pc-windows-msvc",
        &[
            ("u64", 8, 8),
            ("After<u64>", 16, 8),
            ("After<f64>", 16, 8),
            ("After<u128>", 32, 16),
            ("Option<u64>", 16, 8),
        ],
        ("After<u64>", 12, 4),
    );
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
