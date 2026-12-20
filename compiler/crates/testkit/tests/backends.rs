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

#[test]
fn checked_guards_preserve_short_circuit_and_ignore_wrapping_arithmetic() {
    use proverb_codegen::{Prepared, packed::Policy};
    use proverb_erase::{Stmt, Value};
    let ir = erase(
        "
fn bounded(x: u32) -> (r: u32) gives(@(r < 128)) { if x < 128 { x } else { 0 } }
fn guarded(x: u32, y: u32) -> u32 needs(@(y <= x)) {
    let z = x - y;
    if x < y { return 55; }
    let b = bounded(z);
    if b < 128 && y != 0 { return b; }
    10
}
fn wrapped(x: u32, y: u32) -> u32 {
    let z = x.wrapping_sub(y);
    if x < y { return 55; }
    z
}
fn narrow(x: u32) -> u32 {
    let b = bounded(x);
    if b < 127 { return 1; }
    0
}
fn main() -> u32 { guarded(5, 3) }
",
    );
    let opts = test_options();
    for (name, before, after) in [("::guarded", 3, 1), ("::wrapped", 1, 1), ("::narrow", 1, 1)] {
        let id = ir
            .functions
            .iter()
            .position(|f| f.name.ends_with(name))
            .unwrap();
        let prep = Prepared::for_roots(
            proverb_codegen::Interface::new(&ir, 1).unwrap(),
            &opts,
            &[id],
        )
        .unwrap()
        .with_scalar_fusion(true);
        for (policy, n) in [
            (Policy::Original, before),
            (Policy::Scalar, after),
            (Policy::Optimized, after),
        ] {
            let packed = prep.plan_body(id, policy).pack().unwrap();
            let code = packed.code();
            assert_eq!(
                code.instructions()
                    .filter(|s| matches!(s, Stmt::If(..)))
                    .count(),
                n,
                "{name}"
            );
            if name == "::guarded" {
                assert_eq!(
                    code.instructions()
                        .filter(|s| matches!(s, Stmt::Assign(_, Value::Call(..))))
                        .count(),
                    1
                );
            }
            let mut selected = ir.clone();
            selected.functions[id] = packed.header().clone();
            proverb_codegen::Interface::new(&selected, 1).unwrap();
        }
    }
}

#[test]
fn checked_llvm_entry_respects_shared_overlap_and_short_circuit_effects() {
    use proverb_backend_llvm::{NativeOptions, emit_executable_prepared};
    use proverb_codegen::{EntrySource13, Prepared};
    let source = "
fn bounded(x: u32) -> (r: u32) gives(@(r < 128)) { if x < 128 { x } else { 0 } }
fn bump(y: &mut [u32; 4]) -> bool { y[1] = y[1].wrapping_add(1); true }
fn combine(x: &[u32; 4], z: &[u32; 4], y: &mut [u32; 4]) -> u32 {
    let n = bounded(x[0]);
    if n >= 128 && bump(&mut y) { return 1; }
    let m = bounded(z[0]);
    if m >= 128 || bump(&mut y) { return n.wrapping_add(m).wrapping_add(y[1]); }
    2
}
fn main() -> u32 {
    let x = [20u32; 4];
    let mut y = [0u32; 4];
    combine(&x, &x, &mut y)
}
";
    let target = Target::host();
    checked::with_program(source, target, |checked, main| {
        let exe = EntrySource13::new(&checked, &main)
            .unwrap()
            .erase(target, Specialization::AlwaysSpecialize, 1)
            .unwrap();
        let opts = test_options();
        let prepared = Prepared::new(exe.program(), &opts)
            .unwrap()
            .with_scalar_fusion(true);
        let out = emit_executable_prepared(
            &prepared,
            &NativeOptions {
                optimize: true,
                retain_ir: true,
            },
            exe.entry(),
        )
        .unwrap();
        let ir = out.ir.unwrap();
        assert!(ir.contains("ret i32 41"), "{ir}");
    })
    .unwrap();
}

#[test]
fn unsigned_snapshots_survive_only_in_their_checked_scope() {
    use proverb_codegen::{Interface, Prepared, packed::Policy};
    use proverb_erase::{Bound, Stmt};
    let ir = erase(
        "
fn entry(x:u32,y:u32) -> u32 needs(@(x < y), @(y <= 100)) {
    let z=x;
    if z >= 100 { return 99; }
    z
}
fn local(x:u32) -> u32 needs(@(x < 8)) {
    let _p: @(x < 12) = _;
    if x < 12 { return x; }
    77
}
fn equal(x:u32,y:u32) -> u32 needs(@(x < y && y <= 100), @(x === 2)) {
    if x != 2 { return 99; }
    y
}
fn nested(x:u32,y:u32) -> u32 needs(@(y <= 100)) {
    if x < y { if x >= 100 { return 99; } return x; }
    8
}
fn changed(mut x:u32,y:u32) -> u32 needs(@(x < 8)) {
    x = y;
    if x < 8 { return 99; }
    x
}
fn alter(x:&mut u32) { x=88; }
fn called(mut x:u32) -> u32 needs(@(x < 8)) {
    alter(&mut x);
    if x < 8 { return 99; }
    x
}
fn counted(n:u32) -> u32 {
    let mut i=0u32;
    let mut _bound: @(i <= n) = _;
    while i<n {
        if i>n {return 77;}
        i=i+1;
        _bound=_;
    }
    i
}
fn main()->u32 { changed(3,42) }
",
    );
    let opts = test_options();
    let find = |name: &str| {
        ir.functions
            .iter()
            .position(|f| f.name.ends_with(&format!("::{name}")))
            .unwrap()
    };
    for (name, n) in [
        ("entry", 0),
        ("equal", 0),
        ("local", 0),
        ("nested", 1),
        ("changed", 1),
        ("called", 1),
        ("counted", 1),
    ] {
        let id = find(name);
        let original = &ir.functions[id];
        assert!(
            original
                .statements
                .iter()
                .any(|s| matches!(s, Stmt::Order { .. })),
            "{name}"
        );
        if name == "local" {
            assert!(original.statements.iter().any(|s| matches!(
                s,
                Stmt::Order {
                    right: Bound::Literal(12),
                    ..
                }
            )));
        }
        let prep = Prepared::for_roots(Interface::new(&ir, 1).unwrap(), &opts, &[id])
            .unwrap()
            .with_scalar_fusion(true);
        let selected = prep.plan_body(id, Policy::Scalar).pack().unwrap();
        assert_eq!(
            selected
                .code()
                .instructions()
                .filter(|s| matches!(s, Stmt::If(..)))
                .count(),
            n,
            "{name}: {:?}",
            selected.header().statements
        );
        let mut after = ir.clone();
        after.functions[id] = selected.header().clone();
        Interface::new(&after, 1).unwrap();
    }
    let mut bad = ir.clone();
    let f = &mut bad.functions[find("entry")];
    let Some(Stmt::Order { bits, .. }) = f
        .statements
        .iter_mut()
        .find(|s| matches!(s, Stmt::Order { .. }))
    else {
        panic!()
    };
    *bits = 16;
    assert!(Interface::new(&bad, 1).is_err());
}

#[test]
fn core_plans_are_scoped_before_packing() {
    use proverb_erase::{Op, Stmt, Value, chapter13::Planning::*};
    let source = "
fn bounded(x:u32) -> (r:u32) gives(@(r < 64)) { if x < 64 { return x; } 0 }
fn use_bound(x:u32) -> u32 { let r=bounded(x); if r>=64 {return 77;} r }
fn extract(o:Option<u32>) -> u32 needs(@(matches!(o,Some(_)))) {
    match o { Some(x)=>x, None=>unreachable(_), }
}
fn either(o:Option<u32>) -> u32 {
    match o { Some(x)=>x, None=>0, }
}
fn guard(x:u32,y:u32) -> u32 needs(@(x<y),@(y<=100)) {
    if x>=100 { return 77; }
    x
}
fn stale(mut x:u32, y:u32) -> u32 needs(@(x<20)) {
    x=y;
    if x>=20 {return x;}
    7
}
fn update(x:&mut u32){x=44;}
fn called(mut x:u32) -> u32 needs(@(x<20)) {
    update(&mut x);
    if x>=20 {return x;}
    7
}
fn add(x:u32,y:u32) -> u32 needs(@(x<=100),@(y<=100)) {
    let s=x+y;
    if s<x { return 77; }
    s
}
fn ring(i:u32,n:u32) -> u32 needs(@(i<n)) {
    (i%n).wrapping_add(i/n)
}
fn sized(i:u32,n:u32,c:u32)->usize needs(@(i<n),@(n<=c),@(0<c)) {
    (i as usize) % (c as usize)
}
fn sized_free(i:u32,n:u32,c:u32)->usize needs(@(i<n),@(0<c)) {
    (i as usize) % (c as usize)
}
fn trunc(i:u32,c:u32)->u8 needs(@(i<c),@(0<c)) {
    let d=u8::truncate(c);
    if d==0 {return 0;}
    u8::truncate(i) % d
}
fn masks(i:u32,n:u32)->u32 needs(@(i<n),@(n<=256)) {
    (i & 255).wrapping_add(i >> 8)
}
fn wide(i:u32,n:u32)->u32 needs(@(i<n),@(n<=257)) {
    (i & 255).wrapping_add(i >> 8)
}
fn holes(i:u32)->u32 needs(@(i<128)) { i & 253 }
fn ordinary(i:u32,n:u32) -> u32 needs(@(n>0)) {
    (i%n).wrapping_add(i/n)
}
fn forward(i:usize,v:u32)->u32 needs(@(i<16)) {
    let mut buf=[0u32;16];
    buf[i]=v;
    let result=buf[i];
    result
}
fn other(i:usize,j:usize,v:u32)->u32 needs(@(i<16),@(j<16)) {
    let mut buf=[0u32;16];
    buf[i]=v;
    let result=buf[j];
    result
}
fn looped(n:u32)->u32 {
    let mut i=0u32;
    let mut _p:@(i<=n)=_;
    while i<n { if i>n {return 77;} i=i+1; _p=_; }
    i
}
fn changing(mut x:u32, n:u32)->u32 needs(@(x<5)) {
    let mut i=0u32;
    while i<n {
        if x>=5 {return 42;}
        x=6;
        i=i+1;
    }
    0
}
// Sum a prefix using circular addressing into a buffer with spare capacity.
fn padded(x: &[u8; 2097152], _y: &mut [u8; 2097152], n: u32, capacity: u32, _stride: u32) -> u32
    needs(@(n <= capacity), @(capacity <= 2097152))
{
    let mut i = 0u32;
    let mut total = 0u32;
    while i < n {
        let j = i % capacity;
        if j >= 2097152 { return 88; }
        total = total.wrapping_add(x[j as usize] as u32);
        i = i + 1;
    }
    total
}
fn main()->u32 { extract(Some(42)) }
";
    let target = Target::host();
    let inspect = |checked: proverb_erase::chapter13::Checked13<'_>, _: String| {
        let before = checked.program().clone();
        for level in [Reference, Guards, Semantic, Compact, Full] {
            let plan = Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
                .unwrap()
                .with_planning(level);
            let ir = plan.collect(1).unwrap();
            assert_eq!(ir, plan.collect(4).unwrap());
            proverb_codegen::Interface::new(&ir, 1).unwrap();
            let body = |name: &str| {
                &ir.functions
                    .iter()
                    .find(|f| f.name.ends_with(&format!("::{name}")))
                    .unwrap()
                    .statements
            };
            let branches = |name| {
                body(name)
                    .iter()
                    .filter(|s| matches!(s, Stmt::If(..) | Stmt::CasePlace(..) | Stmt::Case(..)))
                    .count()
            };
            assert_eq!(branches("changing"), 2);
            assert_eq!(branches("guard"), usize::from(level == Reference));
            for name in ["called", "stale", "either"] {
                assert_eq!(branches(name), 1, "{name} {level:?}");
            }
            for name in ["add", "extract", "use_bound"] {
                assert_eq!(
                    branches(name),
                    usize::from(level < Semantic),
                    "{name} {level:?}"
                );
            }
            assert!(
                body("use_bound")
                    .iter()
                    .any(|s| matches!(s, Stmt::Assign(_, Value::Call(..))))
            );
            assert_eq!(branches("looped"), if level >= Semantic { 1 } else { 2 });
            assert_eq!(
                body("looped")
                    .iter()
                    .any(|s| matches!(s, Stmt::Order { .. })),
                level < Compact
            );
            let divides = |name| {
                body(name)
                    .iter()
                    .filter(|s| matches!(s, Stmt::Assign(_, Value::Prim(Op::Mod | Op::Div, ..))))
                    .count()
            };
            assert_eq!(divides("ring"), if level == Full { 0 } else { 2 });
            assert_eq!(divides("ordinary"), 2);
            assert_eq!(divides("sized"), usize::from(level != Full));
            assert_eq!(divides("sized_free"), 1);
            assert_eq!(divides("trunc"), 1);
            let bits = |name| {
                body(name)
                    .iter()
                    .filter(|s| matches!(s, Stmt::Assign(_, Value::Prim(Op::BitAnd | Op::Shr, ..))))
                    .count()
            };
            assert_eq!(bits("masks"), if level == Full { 0 } else { 2 });
            assert_eq!(bits("wide"), 2);
            assert_eq!(bits("holes"), 1);
            assert_eq!(divides("padded"), usize::from(level != Full));
            let loads = |name| {
                body(name)
                    .iter()
                    .filter(|s| {
                        matches!(
                            s,
                            Stmt::Assign(_, Value::Use(proverb_erase::Operand::Read(p)))
                                if p.as_local().is_none()
                        )
                    })
                    .count()
            };
            assert_eq!(
                loads("forward") + usize::from(level == Full),
                loads("other")
            );
        }
        assert_eq!(&before, checked.program());
    };
    checked::with_program(source, target, inspect).unwrap();
}

#[test]
fn checked_byte_scans_require_a_bounded_read_only_iteration() {
    use proverb_codegen::{Prepared, optimize::Predicate, packed::Policy};
    use proverb_erase::{Bound, Stmt};
    let source = include_str!("../../../../perf/runtime/streams/lanes_digits.prvb");
    let inspect = |ir: &Program, expected: bool| {
        let id = ir
            .functions
            .iter()
            .position(|f| f.name.ends_with("::process"))
            .unwrap();
        let opts = test_options();
        let prepared = Prepared::new(ir, &opts).unwrap().with_scalar_fusion(true);
        let packed = prepared.plan_body(id, Policy::Optimized).pack().unwrap();
        let scan = packed.rewrite().and_then(|p| p.scan());
        assert_eq!(scan.is_some(), expected);
        if let Some(scan) = scan {
            assert!(!scan.count);
            let Predicate::Ranges(ranges) = &scan.predicate else {
                panic!()
            };
            for b in 0u8..=255 {
                assert_eq!(
                    ranges.iter().any(|r| (r.lo..=r.hi).contains(&(b | r.set))),
                    !b.is_ascii_digit()
                );
            }
        }
    };
    let mut ir = erase(source);
    inspect(&ir, true);
    let f = ir
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("::process"))
        .unwrap();
    let order = f
        .statements
        .iter_mut()
        .find(|s| matches!(s, Stmt::Order { .. }))
        .unwrap();
    let Stmt::Order { right, .. } = order else {
        unreachable!()
    };
    *right = Bound::Literal(2097153);
    inspect(&ir, false);
    let modified = source
        .replace("_y:", "y:")
        .replace("let c =", "y[i as usize] = 7; let c =");
    inspect(&erase(&modified), false);
    inspect(&erase(&source.replace("return i;", "return 42;")), false);
}
