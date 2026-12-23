//! What the three backends promise about any runtime IR, checked on IR that
//! Chapter 13 erased from source: the output does not depend on the thread
//! count, malformed IR is refused before it is indexed, and zero-sized
//! fields take no storage.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_erase::{Linkage, Program, StmtId};
use proverb_target::Target;
use proverb_testkit::{checked, run_c, test_options};

const SOURCE: &str = "
struct Pair { a: u32, b: u32 }

fn sum(p: Pair) -> u32 {
    (p.a % 1000) + (p.b % 1000)
}

pub fn main() -> u32 {
    let mut total: u32 = 0;
    let mut i: u32 = 0;
    while i < 10 {
        total = sum(Pair { a: total, b: i });
        i = i + 1;
    }
    total
}
";

fn erase(source: &str) -> Program {
    let target = Target::host();
    checked::with_program(source, target, |checked, _| {
        Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect(1)
            .unwrap()
    })
    .unwrap()
}

/// The IR with its first function body pointing at no statement.
fn malformed(mut ir: Program) -> (Program, String) {
    let function = ir.functions.iter_mut().find(|f| f.body.is_some()).unwrap();
    function.body = Some(StmtId(usize::MAX));
    let expected = format!(
        "invalid runtime IR: {}: unknown body statement",
        function.name
    );
    (ir, expected)
}

#[test]
fn c_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let one = proverb_backend_c::emit(&ir, &options).unwrap();
    options.threads = 8;
    assert_eq!(one, proverb_backend_c::emit(&ir, &options).unwrap());
    let (ir, expected) = malformed(ir);
    assert_eq!(
        proverb_backend_c::emit(&ir, &options).unwrap_err(),
        expected
    );
    assert_eq!(proverb_backend_c::header(&ir).unwrap_err(), expected);
}

#[test]
fn llvm_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        retain_ir: true,
        ..Default::default()
    };
    let one = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    options.threads = 8;
    let many = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    assert_eq!(one.object, many.object);
    assert_eq!(one.ir, many.ir);
    assert!(one.ir.unwrap().contains("target triple"));
    let (ir, _) = malformed(ir);
    let error = proverb_backend_llvm::emit(&ir, &options, &native)
        .err()
        .unwrap();
    assert!(error.starts_with("invalid runtime IR:"), "{error}");
}

/// The release code for `[x; N]` must not grow with `N`: compile time would
/// grow with it.
#[test]
fn llvm_array_fills_have_the_same_code_size_at_every_length() {
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        retain_ir: true,
        ..Default::default()
    };
    let lines = |fill: &str, count: u32| {
        let mut ir = erase(&format!(
            "pub fn kernel(n: u32) -> u32 {{
    let xs = [{fill}; {count}];
    let mut i = 0usize;
    let mut sum = 0u32;
    while i < {count} {{ sum = sum.wrapping_add(xs[i]); i = i + 1; }}
    sum
}}
pub fn main() -> u32 {{ kernel(7) }}"
        ));
        // LLVM keeps the body of an export, whose argument it does not know.
        let kernel = ir.functions.iter_mut().find(|f| f.name.ends_with("kernel"));
        kernel.unwrap().linkage = Linkage::Export("kernel".into());
        let out = proverb_backend_llvm::emit(&ir, &test_options(), &native).unwrap();
        let text = out.ir.unwrap();
        assert!(text.contains("@kernel"), "{text}");
        text.lines().count()
    };
    for fill in ["0u32", "1u32", "n"] {
        assert_eq!(lines(fill, 1 << 12), lines(fill, 1 << 14), "{fill}");
    }
}

#[test]
fn cranelift_output_is_deterministic_and_malformed_ir_is_rejected() {
    let ir = erase(SOURCE);
    let mut options = test_options();
    options.threads = 1;
    let native = proverb_backend_cranelift::NativeOptions {
        optimize: true,
        retain_ir: true,
    };
    let one = proverb_backend_cranelift::emit(&ir, &options, &native).unwrap();
    options.threads = 8;
    let many = proverb_backend_cranelift::emit(&ir, &options, &native).unwrap();
    assert_eq!(one.object, many.object);
    assert_eq!(one.ir, many.ir);
    assert!(one.ir.unwrap().contains("function"));
    let (ir, _) = malformed(ir);
    let error = proverb_backend_cranelift::emit(&ir, &options, &native)
        .err()
        .unwrap();
    assert!(error.starts_with("invalid runtime IR:"), "{error}");
}

#[test]
fn zero_sized_fields_add_no_native_storage() {
    let ir = erase(
        "
struct Empty {}

struct MixedZero { before: Empty, x: u32, after: () }

pub fn main() -> u32 {
    let m = MixedZero { before: Empty {}, x: 7, after: () };
    m.x
}
",
    );
    let mixed = ir
        .structs
        .iter()
        .position(|s| s.name.ends_with("MixedZero"))
        .unwrap_or_else(|| panic!("no MixedZero in {:?}", ir.structs));
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    let checks = format!(
        "_Static_assert(sizeof(pv_s{mixed}) == sizeof(uint32_t), \"zero-sized fields took storage\");\n_Static_assert(_Alignof(pv_s{mixed}) == _Alignof(uint32_t), \"zero-sized fields changed alignment\");\nint main(void) {{ return 0; }}\n"
    );
    let c = c + &proverb_backend_c::namespace_types(&ir, &checks);
    assert_eq!(run_c(&c, false, true).unwrap(), "");
}
