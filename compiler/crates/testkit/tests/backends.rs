//! What the three backends promise about any runtime IR, checked on IR that
//! Chapter 13 erased from source: the output does not depend on the thread
//! count, malformed IR is refused before it is indexed, and zero-sized
//! fields take no storage.
use proverb_erase::chapter13::{Erasure, Specialization};
use proverb_erase::{Program, StmtId};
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

#[test]
fn packed_release_body_and_original_have_independent_cached_streams() {
    use proverb_codegen::{Prepared, VerifiedProgram, packed::Policy};
    let ir = erase(include_str!(
        "../../../../perf/runtime/external/energy.prvb"
    ));
    let id = ir
        .functions
        .iter()
        .position(|f| f.name.ends_with("::distance"))
        .unwrap();
    let image = VerifiedProgram::new(ir, 1).unwrap();
    let opts = test_options();
    let prepared = Prepared::for_roots(image.interface(), &opts, &[id])
        .unwrap()
        .with_scalar_fusion(true);
    let load = |policy| prepared.plan_body(id, policy).pack().unwrap();
    let original = load(Policy::Original);
    let fused = load(Policy::Scalar);
    let replacement = fused.rewrite().unwrap().body().unwrap();
    assert_ne!(replacement.statements, original.header().statements);
    assert!(
        original
            .code()
            .instructions()
            .eq(original.header().statements.iter().cloned())
    );
    assert!(
        fused
            .code()
            .instructions()
            .eq(replacement.statements.iter().cloned())
    );
    assert!(std::ptr::eq(original.code(), load(Policy::Original).code()));
    assert!(std::ptr::eq(fused.code(), load(Policy::Optimized).code()));
}
